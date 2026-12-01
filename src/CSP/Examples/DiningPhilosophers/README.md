# Dining philosophers

Start with the literate CSP model to see how philosophers synchronize with forks and how a deadlock is reached. The asymmetric model changes acquisition order. Its deadlock-freedom development and the parameterized ring development have separate entry points.

[DiningPhilosophersCSP](DiningPhilosophersCSP.lagda.md) · [DiningPhilosophersCSP_DeadlockFree](DiningPhilosophersCSP_DeadlockFree.agda) · [DiningPhilosophersCSP_DeadlockFreeN](DiningPhilosophersCSP_DeadlockFreeN.agda) · [DiningPhilosophersCSP_SystemP](DiningPhilosophersCSP_SystemP.lagda.md) · [DiningPhilosophersRelational](DiningPhilosophersRelational.lagda.md)

From `src/`, check [DiningPhilosophersCSP_DeadlockFree.agda](DiningPhilosophersCSP_DeadlockFree.agda) with

```sh
agda CSP/Examples/DiningPhilosophers/DiningPhilosophersCSP_DeadlockFree.agda
```
