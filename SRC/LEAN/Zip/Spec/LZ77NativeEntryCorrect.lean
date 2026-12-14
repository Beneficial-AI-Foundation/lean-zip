import Zip.Native.Deflate

/-!
# The compiled level-7 matcher entries equal the proved matcher

`lz77ChainLazyIterPMergedH3` and `lz77ChainLazyIterPMergedNoH3` carry
`@[implemented_by …Native]`: compiled code runs constant-specialised loops
(`lz77LazyMergedLoopH3` / `lz77LazyMergedLoopNoH3`) in place of the generic
`lz77LazyMergedLoop` the correctness proofs are about. `implemented_by` is not
checked by Lean, so this file proves the replacement is an equality.
-/

namespace Zip.Native.Deflate

set_option maxHeartbeats 4000000 in
theorem lz77LazyMergedLoopH3_eq (data : ByteArray)
    (windowSize hashSize prevSize maxChain insertCap goodMatch niceLen lazyDepth lazy2Steps : Nat)
    (useFastLog : Bool) (c h3tab : Array Nat) (pos pLen pMatchPos step : Nat) (acc : TokenArray) :
    lz77LazyMergedLoopH3 data windowSize hashSize prevSize maxChain insertCap goodMatch niceLen
        lazyDepth lazy2Steps useFastLog c h3tab pos pLen pMatchPos step acc =
      lz77LazyMergedLoop data windowSize hashSize prevSize maxChain insertCap goodMatch niceLen
        lazyDepth lazy2Steps true c h3tab pos pLen pMatchPos step acc := by
  fun_induction lz77LazyMergedLoopH3 data windowSize hashSize prevSize maxChain insertCap goodMatch
    niceLen lazyDepth lazy2Steps useFastLog c h3tab pos pLen pMatchPos step acc <;>
  · rw [lz77LazyMergedLoop]
    simp_all (config := { zetaDelta := true, maxSteps := 2000000 }) [lazyAcceptCostNative, h3Seed,
      updateHashesMergedH3GuardedEnabled_eq]
    all_goals grind

set_option maxHeartbeats 4000000 in
theorem lz77LazyMergedLoopNoH3_eq (data : ByteArray)
    (windowSize hashSize prevSize maxChain insertCap goodMatch niceLen lazyDepth lazy2Steps : Nat)
    (useFastLog : Bool) (c h3tab : Array Nat) (pos pLen pMatchPos step : Nat) (acc : TokenArray) :
    lz77LazyMergedLoopNoH3 data windowSize hashSize prevSize maxChain insertCap goodMatch niceLen
        lazyDepth lazy2Steps useFastLog c pos pLen pMatchPos step acc =
      lz77LazyMergedLoop data windowSize hashSize prevSize maxChain insertCap goodMatch niceLen
        lazyDepth lazy2Steps false c h3tab pos pLen pMatchPos step acc := by
  fun_induction lz77LazyMergedLoopNoH3 data windowSize hashSize prevSize maxChain insertCap goodMatch
    niceLen lazyDepth lazy2Steps useFastLog c pos pLen pMatchPos step acc <;>
  · rw [lz77LazyMergedLoop]
    simp_all (config := { zetaDelta := true, maxSteps := 2000000 }) [lazyAcceptCostNative, h3Seed,
      updateHashesMergedH3Guarded]
    all_goals grind

/-- The compiled H3 entry equals the proved one. -/
theorem lz77ChainLazyIterPMergedH3Native_eq :
    @lz77ChainLazyIterPMergedH3Native = @lz77ChainLazyIterPMergedH3 := by
  funext data maxChain windowSize insertCap goodMatch niceLen lazyDepth lazy2Steps
  unfold lz77ChainLazyIterPMergedH3Native lz77ChainLazyIterPMergedH3 lz77ChainLazyIterPMerged
    lz77LazyMergedLoopH3FastLog lz77LazyMergedLoopH3NatLog
  simp only [lz77LazyMergedLoopH3_eq, initialH3Table, ite_true, ite_self]

/-- The compiled no-H3 entry equals the proved one. -/
theorem lz77ChainLazyIterPMergedNoH3Native_eq :
    @lz77ChainLazyIterPMergedNoH3Native = @lz77ChainLazyIterPMergedNoH3 := by
  funext data maxChain windowSize insertCap goodMatch niceLen lazyDepth lazy2Steps
  unfold lz77ChainLazyIterPMergedNoH3Native lz77ChainLazyIterPMergedNoH3 lz77ChainLazyIterPMerged
    lz77LazyMergedLoopNoH3FastLog lz77LazyMergedLoopNoH3NatLog
  simp only [lz77LazyMergedLoopNoH3_eq _ _ _ _ _ _ _ _ _ _ _ _ (initialH3Table false data.size),
    ite_self]

end Zip.Native.Deflate

namespace Zip.Native.Deflate

/-- The third `@[implemented_by]` in the compressor, as a function equality:
    the byte-table distance-code lookup the compiled code runs equals `distCodeWord`. -/
theorem distCodeWordBytesImpl_eq : @distCodeWordBytesImpl = @distCodeWord :=
  funext distCodeWordBytesImpl_eq_distCodeWord

end Zip.Native.Deflate
