import Kernel.Proofs.ScheduleRunRoundPop

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {x y : View} {i v u : Fin 16} {ret : Addr}
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k l : Nat} {b c : PlatformState}

theorem slot_different (ne : i ≠ v) :
    (slotNum i).setWidth 32 ≠ (slotNum v).setWidth 32 := by
  intro eq
  have get (j : Fin 16) : ((slotNum j).setWidth 32).toNat = j.val :=
    (by decide +kernel : ∀ t : Fin 16, ((slotNum t).setWidth 32).toNat = t.val) j
  exact ne (Fin.ext ((get i).symm.trans ((congrArg BitVec.toNat eq).trans (get v))))

theorem owner_same (p : ScanReturn false ret (slotNum v) x)
    (owned : owner x.ram = (slotNum v).setWidth 32) :
    Cert 8 x (AtCurrent v x.ram) := by
  apply Cert.bind (m := 5) (take_slot p.pc p.ax)
  intro y idx
  exact (test_owner idx).weaken fun _ r => r.hit p.tf p.sp owned

theorem same_root (p : ScanReturn false ret (slotNum v) x)
    (owned : owner x.ram = (slotNum v).setWidth 32)
    (cur : current x.ram = (slotNum v).setWidth 32) :
    Cert 10 x (AtRestore v x.ram) := by
  apply Cert.bind (m := 2) (owner_same p owned)
  intro y atCur
  exact (test_current atCur).weaken fun _ test => test.hit cur

theorem owner_other (p : ScanReturn false ret (slotNum v) x)
    (diff : owner x.ram ≠ (slotNum v).setWidth 32) :
    Cert 11 x (OwnerMiss v x.ram) := by
  apply Cert.bind (m := 8) (take_slot p.pc p.ax)
  intro a idx
  apply Cert.bind (m := 3) (test_owner idx)
  intro y test
  exact owner_miss test p.tf p.sp diff

theorem owner_empty (p : ScanReturn false ret (slotNum v) x)
    (empty : owner x.ram = 0xffffffff) :
    Cert 13 x (AtCall v x.ram 0x2074c0 0x201f90 (procAddr v)) := by
  have diff : owner x.ram ≠ (slotNum v).setWidth 32 := by
    have neq := slot_found v
    rw [neq_branch] at neq
    rw [empty]
    exact Ne.symm (by simpa using neq)
  apply Cert.bind (m := 2) (owner_other p diff)
  intro y miss
  exact miss.restore empty

theorem save_before_load (p : ScanReturn false ret (slotNum v) x)
    (old : owner x.ram = (slotNum u).setWidth 32) (ne : u ≠ v) :
    Cert 14 x (fun y => AtCall v x.ram 0x2074b0 0x201f88 (procAddr u) y ∧
      y.regs[15] = procAddr v) := by
  have diff : owner x.ram ≠ (slotNum v).setWidth 32 := by
    rw [old]
    exact slot_different ne
  apply Cert.bind (m := 3) (owner_other p diff)
  intro y miss
  exact save_call miss old

theorem carry_prior {P : Check} {n : Nat} {Z : Resume.Post}
    (plan : Resume.PlanCost e sig P n k b Z) (prior : UserRun.Prior sig k b) :
    Resume.PlanCost e sig P n k b (fun j a => Z j a ∧ UserRun.Prior sig j a) := by
  induction plan with
  | here done => exact .here ⟨done,prior⟩
  | @segment A G Inv Next Done a i y R init normal pause rank down zero post =>
    let full : Resume.Assertion A := fun u j z => Inv u j z ∧ UserRun.Prior sig j z
    have start : full a i y := ⟨init,prior⟩
    refine .segment (G := G) (Next := Next) (Done := Done) start ?_ ?_ rank down zero ?_
    · rintro u j z ⟨inv,prev⟩ more go
      obtain ⟨u',z',o,mv,edge,chk,inv',carry⟩ := normal inv more go
      exact ⟨u',z',o,mv,edge,chk,⟨inv',prev.next carry⟩,carry⟩
    · rintro u j z ⟨inv,_⟩ more go
      obtain ⟨l,t,det,inv',spent⟩ := pause inv more go
      refine ⟨l,t,det,⟨inv',?_⟩,spent⟩
      intro pending
      obtain ⟨m,_,lt,hit⟩ := spent.2 pending
      exact ⟨m,lt,hit⟩
    · rintro u j z done ⟨inv,prev⟩
      exact ⟨post done inv,prev⟩
  | bind _ _ ih next =>
    apply (ih prior).bind
    rintro j a ⟨r,h⟩
    exact next r h

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
registry_journal SlotModel.Schedule.same_root
registry_journal SlotModel.Schedule.owner_empty
registry_journal SlotModel.Schedule.save_before_load
end Kernel.Proofs.Registry.PC.Journal
