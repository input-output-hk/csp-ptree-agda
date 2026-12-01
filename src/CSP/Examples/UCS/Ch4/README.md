# UCS chapter 4. Protocols and routing networks

Start with ABP and its trace refinement for the alternating bit protocol. For routing, compare the naive networks with negotiating and nonblocking variants. Separate token-ring modules address deadlock freedom, observable buffer behavior and the empty-token livelock.

[ABP](ABP.agda) · [ABPRefinement](ABPRefinement.agda) · [General4DivFree](General4DivFree.agda) · [GeneralNetworkLivelock](GeneralNetworkLivelock.agda) · [NonBlockingRingTBuff](NonBlockingRingTBuff.agda) · [RoutingRingNaive](RoutingRingNaive.lagda.md) · [RoutingRingNonBlocking](RoutingRingNonBlocking.agda) · [RoutingRingNonBlockingDivFree](RoutingRingNonBlockingDivFree.agda) · [RoutingTreeNaive](RoutingTreeNaive.lagda.md) · [RoutingTreeNegotiation](RoutingTreeNegotiation.agda) · [RoutingTreeNegotiationDeadlockFree](RoutingTreeNegotiationDeadlockFree.agda) · [RoutingTreeSwap](RoutingTreeSwap.agda) · [SlidingWindow](SlidingWindow.agda) · [Sudoku](Sudoku.agda) · [TokenRing](TokenRing.agda) · [TokenRingDeadlockFree](TokenRingDeadlockFree.agda) · [TokenRingTBuff](TokenRingTBuff.agda)

From `src/`, check [ABPRefinement.agda](ABPRefinement.agda) with

```sh
agda CSP/Examples/UCS/Ch4/ABPRefinement.agda
```
