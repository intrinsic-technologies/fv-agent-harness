import Kernel.Proofs.PrepPciCycleState

namespace Kernel.Proofs.Direct.PrepPci.Cycle
open X86.Machine X86Proofs Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Matched (r : Cycle) (bars : List UInt32) (n : Nat) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → bars.getD j 0 = r.table.getD j 0

structure Checked (r : Cycle) (bars : List UInt32) (x y : View) (p : Pci) : Prop where
  pc : y.pc = r.stop
  held : r.Held x y
  kept : Kept 0x123fec0 x.ram y.ram
  pci : ∃ a, p = {latch := a,bars}
  result : ∃ i, i ≤ 5 ∧ r.index y.regs = bump i ∧ (i = 5 ↔ r.Matched bars 5)

variable {r : Cycle} {g : Setup} {i : Nat} {x y z : View} {a : UInt32} {bars : List UInt32}

theorem Matched.step (old : r.Matched bars i)
    (same : bars.getD (i+1) 0 = r.table.getD (i+1) 0) : r.Matched bars (i+1) := by
  intro j lo hi
  by_cases eq : j = i+1
  · exact eq.symm ▸ same
  · exact old j lo (by omega)

theorem Matched.self (r : Cycle) : r.Matched r.table 5 := fun _ _ _ => rfl

theorem Checked.full {p : Pci} (out : r.Checked r.table x y p) : r.index y.regs = 5 := by
  obtain ⟨i,_,idx,ok⟩ := out.result
  rw [idx,ok.mpr (Matched.self r)]
  rfl

variable [Kernel.Proofs.NetworkConfig]

theorem loop (left : Nat) (eq : i + left = 5) (state : r.AtHead i y)
    (sp : x.sp = 0x123fec0) (held : r.Held x y) (k : Kept 0x123fec0 x.ram y.ram)
    (old : r.Matched bars i) :
    Block g y {latch := a,bars} (r.Checked bars x) := by
  induction left generalizing i y a with
  | zero =>
    have last : i = 5 := by omega
    subst i
    refine Block.cert (enter state (by decide)) ?_
    intro t out
    exact Block.done ⟨by simpa using out.pc,held.trans out.held,by rw [out.ram]; exact k,
      ⟨a,rfl⟩,5,by decide,out.idx,fun _ => old,fun _ => rfl⟩
  | succ n ih =>
    have hi : i < 5 := by omega
    refine Block.cert (enter state (Nat.le_of_lt hi)) ?_
    intro t out
    have pc : t.pc = r.body := by rw [out.pc,ite_eq_right (by omega)]
    have keep := held.trans out.held
    have kt : Kept 0x123fec0 x.ram t.ram := by rw [out.ram]; exact k
    refine Block.bind (r.read (g := g) (a := a) (bars := bars) (i := i+1) pc
      (keep.sp.trans sp) kt.back out.addr (by omega)) ?_
    rintro u p ⟨io,rfl⟩
    have idx := (r.index_io io.keep).trans out.idx
    have bx := (r.addr_io io.keep).trans out.addr
    refine Block.withCode fun code => ?_
    refine Block.cert (check (bars := bars) io.ip code hi idx bx io.eax) ?_
    intro z step
    have held' := (keep.trans (r.held_io io.keep)).trans step.held
    have kept' : Kept 0x123fec0 x.ram z.ram := by rw [step.ram]; exact kt.trans io.kept
    rcases step.out with ⟨again,pass⟩ | ⟨finish,fail⟩
    · exact ih (a := barAddr (i+1)) (by omega) again held' kept' (old.step pass)
    · refine Block.done ⟨finish,held',kept',⟨barAddr (i+1),rfl⟩,i,Nat.le_of_lt hi,step.idx,?_⟩
      exact ⟨fun _ => by omega,fun h => (fail (h (i+1) (by omega) (by omega))).elim⟩

theorem run (r : Cycle) (ip : x.pc = r.start) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x {latch := a,bars} (r.Checked bars x) := by
  refine Block.cert (begin_loop ip) ?_
  rintro y ⟨state,held,mem⟩
  refine loop 5 rfl state sp held (by rw [mem]; exact Kept.refl _ back) ?_
  intro j lo hi
  omega

end Kernel.Proofs.Direct.PrepPci.Cycle
