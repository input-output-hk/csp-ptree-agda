# TPC chapter 2. Synchronization and interleaving

The ATM interacts with a customer under total synchronization. The chained buffers transfer values across a shared event. The interleaving example compares independent loops with a bounded counter.

[ATMParallel](ATMParallel.lagda.md) · [ChainedBuffers](ChainedBuffers.lagda.md) · [Horse](Horse.lagda.md) · [Interleaving](Interleaving.lagda.md)

From `src/`, check [ChainedBuffers.lagda.md](ChainedBuffers.lagda.md) with

```sh
agda CSP/Examples/TPC/Ch2/ChainedBuffers.lagda.md
```
