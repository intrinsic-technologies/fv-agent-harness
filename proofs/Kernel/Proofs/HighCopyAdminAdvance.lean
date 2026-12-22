import Kernel.Proofs.HighCopyAdminStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit.Reply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc next s dst : Addr} {h n i j : Nat}
  {r : BitVec 5} {src : BitVec 3} {disp : BitVec 32} {offset : BitVec 8}

theorem Progress.extend (cur : Progress w e dst h b pc (n+8) x)
    (buf : Buffer dst) (rd : Read w e h n r (pc+8) x y)
    (wr : Written w e dst h n next y z)
    (small : r.toNat ≤ 1) (useAx : 24 ≤ n → r.toNat ≠ 0) :
    Progress w e dst h b next n z := by
  have step := rd.toStep.trans wr.toStep
  have keep : KeepsRegs [0,1] x.cpu.GPR y.cpu.GPR :=
    rd.keep.mono (by simp; omega)
  refine ⟨cur.toStep.trans step,wr.pc,?_,?_,?_,?_,?_,?_,
    cur.frame.trans ((rd.frame.mono fun _ hp => hp.1).trans wr.frame),?_⟩
  · rw [wr.regs]
    exact cur.keep.trans (keep.mono (by simp))
  · intro more
    have same := rd.keep 0 (by decide) (by simp; exact Ne.symm (useAx more))
    rw [wr.regs,same,cur.ax (by omega)]
  · rw [wr.regs,keep 2 (by decide) (by decide),cur.dx,step.word_eq (n := 8) (by decide)]
  · rw [wr.regs,keep 6 (by decide) (by decide),cur.si]
  · rw [wr.regs,keep 7 (by decide) (by decide),cur.di]
  · rw [wr.regs,keep 8 (by decide) (by decide),cur.tag]
  · intro j lt done
    apply wr.bytes j lt
    by_cases hit : n ≤ j ∧ j < n+8
    · exact .inl hit
    · have inside : DmaRun.AcqArea (bump (slot h)+bump j) := by
        have q := (DmaRun.acq_inside h j 1 (by omega)).byte 0 (by decide)
        simpa using q
      right
      rw [rd.frame _ (buf.stable cur.ready.cpu.world lt),rd.acq _ inside]
      exact cur.bytes j lt (by omega)

theorem Progress.advance (cur : Progress w e dst h b pc (n+8) x)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Buffer dst)
    (rd : LoadSite pc (load64 0x48 src (address disp)))
    (wr : Site (pc+8) (Form.store64 0x48 src (.base 6 (.d8 offset))))
    (noRead : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (noWrite : (pc+8 == 0x202310) = false)
    (fromSlot : disp.signExtend 64 = 0x1000 + bump n)
    (toStack : offset.signExtend 64 = bump n)
    (lo : 16 ≤ n) (hi : n+8 ≤ 64)
    (small : (Form.operandReg 0x48 src).toNat ≤ 1)
    (useAx : 24 ≤ n → (Form.operandReg 0x48 src).toNat ≠ 0) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 2 i x
      (fun _ => Progress w e dst h b (pc+8+4) n) := by
  refine (read (n := n) (r := Form.operandReg 0x48 src) rd noRead fromSlot hi
    he cur.ready cur.answer cur.poll cur.ip hh (cur.ax (by omega)) cur.di).bind (m := 1) ?_
  intro j y got
  have si := (got.keep 6 (by decide) (by simp; omega)).trans cur.si
  have val := got.value.trans (got.toStep.word_eq hi).symm
  refine (store (n := n) wr noWrite toStack hi he got.ready got.answer got.poll got.pc buf si val).weaken ?_
  intro k z wrote
  exact cur.extend buf got wrote small useAx

theorem Progress.suffix (cur : Progress w e dst h b 0x209ea3 64 x)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Buffer dst) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 12 i x
      (fun _ => Progress w e dst h b 0x209eeb 16) := by
  refine (cur.advance (n := 56) he hh buf ip209ea3 ip209eab (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 10) ?_
  intro _ _ a
  refine (a.advance (n := 48) he hh buf ip209eaf ip209eb7 (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 8) ?_
  intro _ _ c
  refine (c.advance (n := 40) he hh buf ip209ebb ip209ec3 (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 6) ?_
  intro _ _ d
  refine (d.advance (n := 32) he hh buf ip209ec7 ip209ecf (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 4) ?_
  intro _ _ f
  refine (f.advance (n := 24) he hh buf ip209ed3 ip209edb (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)).bind (m := 2) ?_
  intro _ _ g
  exact g.advance (n := 16) he hh buf ip209edf ip209ee7 (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)

end Kernel.Proofs.Direct.NicAdmin.Submit.Reply
