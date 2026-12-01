# CSP examples

The textbook collections group examples by chapter. Each chapter guide links the models and proof files and gives a command to check a representative module.

- [The Theory and Practice of Concurrency](TPC/README.md)
- [Understanding Concurrent Systems](UCS/README.md)

## Worked models

- [Dining philosophers](DiningPhilosophers/README.md)
- [Vending machine and LTL](VendingMachine/README.md)
- [Value-level synchronization](IO/README.md)
- [Priority and biased choice](priority/README.md)

## Standalone examples

Start with InvariantMini for a stable-failures refinement using a progress invariant, or FSimTower for a simulation assembled from component simulations. RefinementOrderCounterexamples documents the relationship between failures-divergences and trace containment. The other modules exercise individual operators.

[Example](Example.agda) · [FSimTower](FSimTower.agda) · [InvariantMini](InvariantMini.agda) · [PriSanity](PriSanity.agda) · [RefinementOrderCounterexamples](RefinementOrderCounterexamples.agda) · [RenameSanity](RenameSanity.agda) · [ReplicationFDSanity](ReplicationFDSanity.agda) · [ReplicationIndexOrder](ReplicationIndexOrder.agda) · [ReplicationSanity](ReplicationSanity.agda) · [ThrowInterruptSanity](ThrowInterruptSanity.agda)

From `src/`, check [InvariantMini.agda](InvariantMini.agda) with

```sh
agda CSP/Examples/InvariantMini.agda
```
