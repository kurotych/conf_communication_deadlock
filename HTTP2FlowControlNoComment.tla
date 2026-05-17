------------------------------ MODULE HTTP2FlowControl ------------------------------
EXTENDS Naturals

CONSTANTS
    MAX_WINDOW,
    CHUNK,
    TOTAL_DATA

ASSUME CHUNK > 0 /\ MAX_WINDOW >= CHUNK

Peers == {"client", "server"}

Other == [client |-> "server", server |-> "client"]

VARIABLES
    window,
    buffer,
    sent,
    state

Vars == << window, buffer, sent, state >>

Inc(f, p) == [f EXCEPT ![p] = f[p] + CHUNK]
Dec(f, p) == [f EXCEPT ![p] = f[p] - CHUNK]
To(p, s)  == [state EXCEPT ![p] = s]

Init ==
    /\ window = [p \in Peers |-> MAX_WINDOW]
    /\ buffer = [p \in Peers |-> 0]
    /\ sent   = [p \in Peers |-> 0]
    /\ state  = [p \in Peers |-> "Sending"]

SendProgress(p) ==
    /\ state[p]  = "Sending"
    /\ sent[p] + CHUNK < TOTAL_DATA
    /\ window[p] > CHUNK
    /\ window' = Dec(window, p)
    /\ buffer' = Inc(buffer, p)
    /\ sent'   = Inc(sent, p)
    /\ UNCHANGED state

SendBlock(p) ==
    /\ state[p]  = "Sending"
    /\ sent[p] + CHUNK < TOTAL_DATA
    /\ window[p] = CHUNK
    /\ window' = Dec(window, p)
    /\ buffer' = Inc(buffer, p)
    /\ sent'   = Inc(sent, p)
    /\ state'  = To(p, "Blocked")

SendComplete(p) ==
    /\ state[p]  = "Sending"
    /\ sent[p] + CHUNK = TOTAL_DATA
    /\ window[p] >= CHUNK
    /\ window' = Dec(window, p)
    /\ buffer' = Inc(buffer, p)
    /\ sent'   = Inc(sent, p)
    /\ state'  = To(p, "Done")

Unblock(p) ==
    /\ state[p]  = "Blocked"
    /\ window[p] >= CHUNK
    /\ state' = To(p, "Sending")
    /\ UNCHANGED << window, buffer, sent >>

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

Deadlocked == \A p \in Peers : state[p] = "Blocked"

NoDeadlock == ~Deadlocked

EventuallyFree == []<>(~Deadlocked)

Conservation == \A p \in Peers : window[p] + buffer[p] = MAX_WINDOW

=============================================================================
