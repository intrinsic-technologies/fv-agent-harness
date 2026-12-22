import Kernel.Proofs.SysCallDup2Lookup
import Kernel.Proofs.ColdGuardSlotFcntlRun

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (lookupResult lookupCost Caller AtRet Returned)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {p : Fin 16} {ret : Addr}

def Early (x : View) (p : Fin 16) : Prop :=
  lookupResult p x ≠ 0 ∨ 31 < x.regs[2].toNat ∨ x.regs[6] = x.regs[2]

instance (x : View) (p : Fin 16) : Decidable (Early x p) := by
  unfold Early
  infer_instance

def earlyResult (x : View) (p : Fin 16) : Addr :=
  if lookupResult p x ≠ 0 then lookupResult p x else
  if 31 < x.regs[2].toNat then -9 else x.regs[2]

def prologueCost (x : View) (p : Fin 16) : Nat :=
  lookupCost x + (if lookupResult p x = 0 then
    3 + (if 31 < x.regs[2].toNat then 1 else 2 + (if x.regs[6] = x.regs[2] then 2 else 0))
  else 1)

structure Body (x y : View) : Prop where
  pc : y.pc = 0x202e36
  regs : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem same (pc : x.pc = 0x202e2d) :
    Cert 2 x (fun y => y.pc = (if x.regs[6] = x.regs[2] then 0x202e32 else 0x202e36) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip202e2d with []
  refine Cert.jcc ip202e30 0x202e36 0x202e32 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  by_cases eq : x.regs[6] = x.regs[2] <;> simp [eq]

theorem equal (pc : x.pc = 0x202e32) :
    Cert 1 x (AtRet x 0x202e35 x.regs[2] x.ram) := by
  apply Cert.atPc pc
  slot_step ip202e32 with []
  apply Cert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne.1]

theorem prologue (pc : x.pc = 0x202df0) (c : Caller x p ret) :
    Cert (prologueCost x p) x (fun y =>
      if Early x p then Returned x ret (earlyResult x p) x.ram y else Body x y) := by
  unfold prologueCost
  refine (lookup pc c.arg).bind ?_
  intro y h
  by_cases ok : lookupResult p x = 0
  · rw [ite_eq_left ok]
    have ip : y.pc = 0x202e20 := by rw [h.pc,ok]; simp [next]
    refine (newBound ip).bind ?_
    intro z hz
    have r2 : y.regs[2] = x.regs[2] := h.regs 2 (by decide) (by decide)
    have r6 : y.regs[6] = x.regs[6] := h.regs 6 (by decide) (by decide)
    by_cases big : 31 < x.regs[2].toNat
    · rw [ite_eq_left big]
      have ipz : z.pc = 0x202e1f := by rw [hz.pc,r2,ite_eq_left big]
      have hold : AtRet x 0x202e1f (-9) x.ram z :=
        ⟨ipz,hz.result,(h.regs.trans hz.regs).mono (by intro i hi; simp at hi ⊢; omega),
          hz.ram.trans h.ram⟩
      refine (hold.finish ip202e1f c.stack c.low c.word).weaken ?_
      intro w hw
      have e : Early x p := .inr (.inl big)
      have er : earlyResult x p = -9 := by
        unfold earlyResult
        rw [ite_eq_right (fun hh => hh ok),ite_eq_left big]
      rw [ite_eq_left e,er]
      exact hw
    · rw [ite_eq_right big]
      have ipz : z.pc = 0x202e2d := by rw [hz.pc,r2,ite_eq_right big]
      refine (same ipz).bind ?_
      intro u hu
      obtain ⟨ipu,regs,mem⟩ := hu
      have z2 : z.regs[2] = x.regs[2] := (hz.regs 2 (by decide) (by decide)).trans r2
      have z6 : z.regs[6] = x.regs[6] := (hz.regs 6 (by decide) (by decide)).trans r6
      rw [z6,z2] at ipu
      by_cases eq : x.regs[6] = x.regs[2]
      · rw [ite_eq_left eq]
        rw [ite_eq_left eq] at ipu
        show Cert (1+1) u _
        refine (equal ipu).bind ?_
        intro v hv
        have u2 : u.regs[2] = x.regs[2] := by rw [regs]; exact z2
        have hold : AtRet x 0x202e35 x.regs[2] x.ram v :=
          ⟨hv.pc,hv.result.trans u2,
            fun j hj ne => (hv.regs j hj ne).trans (by
              rw [regs]
              exact (hz.regs j hj (by simp at ne ⊢; omega)).trans
                (h.regs j hj (by simp at ne ⊢; omega))),
            hv.ram.trans (mem.trans (hz.ram.trans h.ram))⟩
        refine (hold.finish ip202e35 c.stack c.low c.word).weaken ?_
        intro w hw
        have e : Early x p := .inr (.inr eq)
        have er : earlyResult x p = x.regs[2] := by
          unfold earlyResult
          rw [ite_eq_right (fun hh => hh ok),ite_eq_right big]
        rw [ite_eq_left e,er]
        exact hw
      · rw [ite_eq_right eq]
        rw [ite_eq_right eq] at ipu
        apply Cert.done
        have ne : ¬ Early x p := by
          rintro (bad | bad | bad)
          · exact bad ok
          · exact big bad
          · exact eq bad
        rw [ite_eq_right ne]
        refine ⟨ipu,?_,mem.trans (hz.ram.trans h.ram)⟩
        intro j hj ne
        rw [regs]
        exact (hz.regs j hj ne).trans (h.regs j hj ne)
  · rw [ite_eq_right ok]
    have ip : y.pc = 0x202e1f := by rw [h.pc]; unfold next; rw [ite_eq_right ok]
    have hold : AtRet x 0x202e1f (lookupResult p x) x.ram y :=
      ⟨ip,h.result,h.regs.mono (by intro i hi; simp at hi ⊢; omega),h.ram⟩
    refine (hold.finish ip202e1f c.stack c.low c.word).weaken ?_
    intro w hw
    have e : Early x p := .inl ok
    have er : earlyResult x p = lookupResult p x := by
      unfold earlyResult
      rw [ite_eq_left ok]
    rw [ite_eq_left e,er]
    exact hw

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
