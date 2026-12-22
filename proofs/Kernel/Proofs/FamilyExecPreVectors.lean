import Kernel.Proofs.FamilyExecPreEnvpIter

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem loopMemStart {i : Fin 16} {rs : Direct.ProcessRun.Regs} {m : Ram}
    (cm : CallMem i (resetArgs m)) (sf : SavedFrame rs (resetArgs m))
    (pr : ∀ j, j < 8 → (peek (resetArgs m) (0x123fec0 + bump j)).isSome) :
    LoopMem i rs (memStore (resetArgs m) 0x123fee0 rs[1]) := by
  have fr : Frame (fun p => ¬ Window 0x123fee0 8 p) (resetArgs m)
      (memStore (resetArgs m) 0x123fee0 rs[1]) :=
    Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun p hp lo hi => by
      have e : (0x123fee0 : Addr).toNat = 0x123fee0 := by decide
      rw [e] at lo hi
      exact hp ⟨lo,by omega⟩
  have kw : ∀ a : Addr, 0x123fee8 ≤ a.toNat → a.toNat + 8 ≤ 0x123ff20 →
      memLoad (memStore (resetArgs m) 0x123fee0 rs[1]) a 64 = memLoad (resetArgs m) a 64 :=
    fun a lo hi => fr.load ⟨by omega,by omega,fun _ l u => by unfold Window; omega⟩
  refine ⟨cm.frame (execWin_store _ _ (fun p lo hi => by
      have e : (0x123fee0 : Addr).toNat = 0x123fee0 := by decide
      rw [e] at lo hi
      exact .inl ⟨by omega,by omega⟩) (by decide)),?_,?_,?_,?_⟩
  · direct_readback [sf.bxWord]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [kw _ (by decide) (by decide)]; exact sf.bxWord
    · rw [kw _ (by decide) (by decide)]; exact sf.r12Word
    · rw [kw _ (by decide) (by decide)]; exact sf.r13Word
    · rw [kw _ (by decide) (by decide)]; exact sf.r14Word
    · rw [kw _ (by decide) (by decide)]; exact sf.r15Word
    · rw [kw _ (by decide) (by decide)]; exact sf.bpWord
    · rw [kw _ (by decide) (by decide)]; exact sf.retWord
  · unfold resetArgs
    have h0 : memLoad (memStore (memStore (memStore (memStore m 0x210b18 (0 : Addr)) 0x210b10
        (0 : BitVec 32)) 0x210b14 (0 : BitVec 32)) 0x123fee0 rs[1]) 0x210b18 64 = 0 := by
      direct_readback [sf.bxWord]
    rw [h0]
    decide
  · intro j hj
    rw [fr _ (by have := slot_byte j hj; unfold Window; omega)]
    exact pr j hj

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
