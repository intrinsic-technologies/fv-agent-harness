import Kernel.Proofs.IngressRunMaskAnd

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions IngressFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y l r b : PlatformState} {i : Nat} {J : Strengthening}

abbrev testOp := Form.test64 0x4d 0xff
abbrev branchOp := Form.jcc 4 0x4b
abbrev retryOp := Form.signed32 0x48 0xc0 0xfffffff5

omit [Kernel.Proofs.NetworkConfig] in
theorem test_zero (s : View) (q : Sample) (zero : s.regs[15] = 0) :
    (testOp.eval s q).flags = (testSpec (oracleBit q.oracle) (0 : Addr) 0).store s.flags := by
  change (testSpec _ s.regs[15] s.regs[15]).store _ = _
  rw [zero]

theorem MaskState.test (h : MaskState w e rx x y) (pair : Pair J w e rx sig b i x y)
    (ip : x.cpu.RIP = 0x2097c0) (zero : x.cpu.GPR[15] = 0)
    (left : Issued w e sig i x l testOp) (right : Issued w (withRx e rx) sig i y r testOp) :
    MaskResult w e rx l r := by
  have book := left.residue_eq right h.aligned h.same 3 (.bits 1) (fun _ => false) rfl rfl
  have lp : l.cpu.RIP = 0x2097c3 := left.ip.trans (show x.cpu.RIP + 3 = _ by rw [ip]; rfl)
  have pc : l.cpu.RIP = r.cpu.RIP := by
    rw [left.ip,right.ip]
    exact congrArg (fun a : Addr => a + 3) h.same
  have other : y.cpu.GPR[15] = 0 := (h.keep 15 (by decide) (by decide)).trans zero
  have fl : l.cpu.RFLAGS = r.cpu.RFLAGS := by
    rw [left.flags,right.flags,test_zero _ _ zero,test_zero _ _ other,h.aligned.reading_eq pair]
    exact h.aligned.overwrite _
  refine MaskState.next left right book pc fl ?_ (.branch lp fl ?_)
  · rw [left.regs,right.regs]; exact h.keep
  · rw [left.flags,test_zero _ _ zero,StatusFlags.ofRFLAGS_store]
    rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem branch_taken (s : View) (q : Sample) (ip : s.pc = 0x2097c3)
    (take : condHolds 4 (StatusFlags.ofRFLAGS s.flags) = true) :
    (branchOp.eval s q).pc = 0x209810 := by
  simp only [branchOp,Form.jcc,take,↓reduceIte,ip]
  decide +kernel

theorem MaskState.branch (h : MaskState w e rx x y) (ip : x.cpu.RIP = 0x2097c3)
    (same : x.cpu.RFLAGS = y.cpu.RFLAGS)
    (take : condHolds 4 (StatusFlags.ofRFLAGS x.cpu.RFLAGS) = true)
    (left : Issued w e sig i x l branchOp) (right : Issued w (withRx e rx) sig i y r branchOp) :
    MaskResult w e rx l r := by
  have book := left.residue_eq right h.aligned h.same 2 .pure
    (fun f => condHolds 4 (StatusFlags.ofRFLAGS f)) rfl (by rw [same])
  have lp := left.ip.trans (branch_taken _ _ ip take)
  have rp := right.ip.trans (branch_taken _ _ (h.same.symm.trans ip)
    (show condHolds 4 (StatusFlags.ofRFLAGS y.cpu.RFLAGS) = true by rw [← same,take]))
  have fl : l.cpu.RFLAGS = r.cpu.RFLAGS := by rw [left.flags,right.flags]; exact same
  refine MaskState.next left right book (lp.trans rp.symm) fl ?_ (.discard lp fl)
  rw [left.regs,right.regs]
  exact h.keep

omit [Kernel.Proofs.NetworkConfig] in
theorem replace_zero {a b : View} (keep : KeepsRegs [0] a.regs b.regs) (q t : Sample) :
    (retryOp.eval a q).regs = (retryOp.eval b t).regs := by
  change Vector.set a.regs 0 (0xfffffffffffffff5 : Addr) = Vector.set b.regs 0 _
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_set,Vector.getElem_set]
  split
  · rfl
  · rename_i ne
    exact (keep j hj (by simp; omega)).symm

theorem MaskState.discard (h : MaskState w e rx x y) (same : x.cpu.RFLAGS = y.cpu.RFLAGS)
    (left : Issued w e sig i x l retryOp) (right : Issued w (withRx e rx) sig i y r retryOp) :
    MaskResult w e rx l r := by
  have book := left.residue_eq right h.aligned h.same 7 .pure (fun _ => false) rfl rfl
  refine MaskState.done left book ?_ ?_ ?_
  · rw [left.ip,right.ip]
    exact congrArg (fun a : Addr => a + 7) h.same
  · rw [left.flags,right.flags]; exact same
  · rw [left.regs,right.regs]
    exact replace_zero h.keep _ _

end Kernel.Proofs.Direct.RunIngress
