import Kernel.Proofs.EntryRestoreRepCore
import X86Proofs.Instructions.Stos.Generated.Rep.Decode

namespace Kernel.Proofs.Direct.EntryRestore.Rep
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Platform

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true

variable {σ : Type} [PhysicalMemory σ] [inst : Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

theorem fetch (k : Op) (p : Addr) (s : X86.State σ) (stride : Prelude.UnitStringStride inst)
    (hf : MemoryModel.FetchReady (beforeFetch (clearResumeFlag s))) (feat : DecoderFeatures (clearResumeFlag s))
    (code : BytesAt (clearResumeFlag s) (clearResumeFlag s).RIP k.bytes)
    (low : s.RIP.toNat + k.bytes.length ≤ memoryLimit σ)
    (df : DirectionFlagClear (clearResumeFlag s).RFLAGS)
    (nz : regRcx s ≠ 0) (wr : MappedWrite p k.bits (stage k s)) :
    Fetch_And_Execute.run (beforeFetch (clearResumeFlag s)) = some (.ok (),iteration k p s) := by
  have mode (j : Nat) : In64BitMode (afterFetches (beforeFetch (clearResumeFlag s)) j) :=
    in64BitMode_of_flatCode64 (MemoryModel.fetchReady_cs (MemoryModel.fetchReady_afterFetches hf j))
      (MemoryModel.fetchReady_lma (MemoryModel.fetchReady_afterFetches hf j))
  cases k with
  | q =>
    have rex : RexPrefix (0x48 : UInt8).toBitVec := by unfold RexPrefix; decide
    have pre : ∀ v ∈ ([0xf3,0x48] : List UInt8), ScanPrefix v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl)
      · exact scanPrefix_f3
      · exact rex.scanPrefix
    have scan := fetchAndExecute_scan_legacy0_of_fetchReady (beforeFetch (clearResumeFlag s)) hf
      [0xf3,0x48] 0xab [] pre (legacyOpcode_of_check _ ⟨by decide,by decide⟩) (by decide) code low
    rw [scanContext_f3_rex _ _ (rex := 0x48) rex] at scan
    let ctx := repRexContext s.DS 0x48
    have dec := decodeLegacy0_run_of_AB_rep_stosq_model (clearResumeFlag s) hf feat ctx
      rfl rfl rfl Op.q.bytes 2 (by decide) rfl code low
    let t := afterFetches (beforeFetch (clearResumeFlag s)) (2 + 2)
    have count : rcx.read t = regRcx s := by rw [Operand.read_reg64] <;> rfl
    have form : (X86.Instructions.REP_STOSQ_0 (nextIP .q s) ctx).run t =
        (.ok (),iteration .q p s) := by
      rw [← stepIteration]
      exact rep_stosq_mapped stride t _ ctx (mode _) rfl rfl rfl rfl df
        (fun eq => nz (count.symm.trans eq)) wr
    rw [scan]
    have done := dec.trans (congrArg some form)
    exact completeDecoded_run_ok true _ done
  | b =>
    have pre : ∀ v ∈ ([0xf3] : List UInt8), ScanPrefix v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro _ rfl; exact scanPrefix_f3
    have scan := fetchAndExecute_scan_legacy0_of_fetchReady (beforeFetch (clearResumeFlag s)) hf
      [0xf3] 0xaa [] pre (legacyOpcode_of_check _ ⟨by decide,by decide⟩) (by decide) code low
    rw [scanContext_f3] at scan
    let ctx := repContext s.DS
    have dec := decodeLegacy0_run_of_AA_rep_stosb_model (clearResumeFlag s) hf feat ctx
      rfl rfl Op.b.bytes 1 (by decide) rfl code low
    let t := afterFetches (beforeFetch (clearResumeFlag s)) (1 + 2)
    have count : rcx.read t = regRcx s := by rw [Operand.read_reg64] <;> rfl
    have form : (X86.Instructions.REP_STOSB_0 (nextIP .b s) ctx).run t =
        (.ok (),iteration .b p s) := by
      rw [← stepIteration]
      exact rep_stosb_mapped stride t _ ctx (mode _) rfl rfl rfl df
        (fun eq => nz (count.symm.trans eq)) wr
    rw [scan]
    have done := dec.trans (congrArg some form)
    exact completeDecoded_run_ok true _ done

end Kernel.Proofs.Direct.EntryRestore.Rep
