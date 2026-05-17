------------------------------ MODULE HTTP2FlowControl ------------------------------

(*
  Formal verification of the HTTP/2 flow control communication deadlock
  described in RFC 9113 §5.2.2 and curl issue #16955.

  Both peers use a send-first strategy:

      while data_remaining:
          send(chunk)       (* blocks when window = 0 *)
      read_response()       (* only reached after all data is sent *)

  Each peer transitions through three states:
    Sending -- actively sending; has budget and data remaining
    Blocked -- window exhausted mid-transfer; blocked on send()
    Done    -- all data sent; now reading and issuing WINDOW_UPDATE

  Deadlock: both peers reach Blocked simultaneously.
  This is only possible when TOTAL_DATA > MAX_WINDOW.
*)

EXTENDS Naturals

CONSTANTS
    MAX_WINDOW,   \* initial flow control window size (in bytes)
    CHUNK,        \* bytes transferred per send call
    TOTAL_DATA    \* bytes each peer wants to send

ASSUME CHUNK > 0 /\ MAX_WINDOW >= CHUNK

Peers == {"client", "server"} \*  a set with two string elements.

Other == [client |-> "server", server |-> "client"] \*  a function (maping) 

VARIABLES
    window,   \* window[p]: bytes p is still allowed to send
    buffer,   \* buffer[p]: bytes sent by p, buffered at Other[p]
    sent,     \* sent[p]:   total bytes p has sent so far
    state     \* state[p]:  "Sending" | "Blocked" | "Done"

Vars == << window, buffer, sent, state >>

\* Helper operators — update a single peer's component by one CHUNK
\* e.g. Inc(window, "client") = [window EXCEPT !["client"] = window["client"] + CHUNK]
Inc(f, p) == [f EXCEPT ![p] = f[p] + CHUNK]
Dec(f, p) == [f EXCEPT ![p] = f[p] - CHUNK]
To(p, s)  == [state EXCEPT ![p] = s]

Init ==
    /\ window = [p \in Peers |-> MAX_WINDOW]
    /\ buffer = [p \in Peers |-> 0]
    /\ sent   = [p \in Peers |-> 0]
    /\ state  = [p \in Peers |-> "Sending"]

(*
  Peer p sends one chunk; window has room for at least one more after this.
  send() returns immediately — p keeps sending.
*)
SendProgress(p) ==
    /\ state[p]  = "Sending"
    /\ sent[p] + CHUNK < TOTAL_DATA
    /\ window[p] > CHUNK
    /\ window' = Dec(window, p)
    /\ buffer' = Inc(buffer, p)
    /\ sent'   = Inc(sent, p)
    /\ UNCHANGED state

(*
  Peer p sends the last chunk the window allows; data still remains.
  Window reaches zero — send() blocks waiting for WINDOW_UPDATE.
  While blocked, p cannot call read().
*)
SendBlock(p) ==
    /\ state[p]  = "Sending"
    /\ sent[p] + CHUNK < TOTAL_DATA
    /\ window[p] = CHUNK
    /\ window' = Dec(window, p)
    /\ buffer' = Inc(buffer, p)
    /\ sent'   = Inc(sent, p)
    /\ state'  = To(p, "Blocked")

(*
  Peer p sends its last chunk of data.
  send() returns — p moves on to reading the peer's response.
*)
SendComplete(p) ==
    /\ state[p]  = "Sending"
    /\ sent[p] + CHUNK = TOTAL_DATA
    /\ window[p] >= CHUNK
    /\ window' = Dec(window, p)
    /\ buffer' = Inc(buffer, p)
    /\ sent'   = Inc(sent, p)
    /\ state'  = To(p, "Done")

(*
  WINDOW_UPDATE received: Other[p] read from its buffer, restoring p's budget.
  The blocked send() call returns — p resumes sending.
*)
Unblock(p) ==
    /\ state[p]  = "Blocked"
    /\ window[p] >= CHUNK
    /\ state' = To(p, "Sending")
    /\ UNCHANGED << window, buffer, sent >>

(*
  Peer p reads one chunk of incoming data and issues WINDOW_UPDATE to Other[p].
  Only possible after all sending is complete (Done state).
*)
Read(p) ==
    /\ state[p] = "Done"
    /\ buffer[Other[p]] >= CHUNK
    /\ buffer' = Dec(buffer, Other[p])
    /\ window' = Inc(window, Other[p])
    /\ UNCHANGED << sent, state >>

Next ==
    \E p \in Peers :
        \/ SendProgress(p)
        \/ SendBlock(p)
        \/ SendComplete(p)
        \/ Unblock(p)
        \/ Read(p)


Spec == Init /\ [][Next]_Vars

(*
  Both peers are Blocked: each waits for a WINDOW_UPDATE the other will
  never send — Done is unreachable when TOTAL_DATA > MAX_WINDOW, so
  Read never fires and windows are never restored.

  Matches RFC 9113 §5.2.2: "Failure to read promptly could lead to a
  deadlock when critical frames, such as WINDOW_UPDATE, are not read
  and acted upon."
*)
Deadlocked == \A p \in Peers : state[p] = "Blocked"

NoDeadlock == ~Deadlocked

EventuallyFree == []<>(~Deadlocked)

Conservation == \A p \in Peers : window[p] + buffer[p] = MAX_WINDOW

=============================================================================
