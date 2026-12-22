import Harness.Proofs.ProcessToolsIssue
import Harness.Proofs.ProcessResultsRoute

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open Harness.Spec.Runtime ToolsShared
open Kernel.Spec.Guarantees
open ProcessView (Call User Next pid)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {q : Fin 16} {s t : CPU} {k n b j l h pc : Nat}

structure Trace (r : KernelRun) (q : Fin 16) (k n b h : Nat) : Prop where
  kernel : Kernel
  cov : r.Covered (k+n)
  pv : ToolsView r k n
  follow : Follows r k n q
  low : k ≤ b
  high : h < k+n
  target : Call large r.state q h
  stays : ∀ m, b ≤ m → m ≤ h → pid r.state m q = pid r.state h q

structure Visit (r : KernelRun) (q : Fin 16) (b h j : Nat) (s : CPU) : Prop where
  lo : b ≤ j
  hi : j ≤ h
  active : Active r j q s

structure Quiet (r : KernelRun) (q : Fin 16) (j l : Nat) : Prop where
  le : j ≤ l
  silent : ∀ m, j ≤ m → m < l → ¬ Call large r.state q m

theorem Quiet.refl : Quiet r q j j :=
  ⟨Nat.le_refl _,fun _ lo hi => False.elim (Nat.not_lt_of_le lo hi)⟩

theorem Quiet.prepend {m : Nat} (rest : Quiet r q l m)
    (next : Next r.state q j l) (miss : ¬ Call large r.state q j) :
    Quiet r q j m := by
  refine ⟨Nat.le_trans (Nat.le_of_lt next.order) rest.le,?_⟩
  intro x lo hi call
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · subst x
    exact miss call
  rcases Nat.lt_or_ge x l with before | after
  · exact next.away x lt before ⟨call.1,call.2.1⟩
  exact rest.silent x after hi call

theorem Trace.next (w : Trace r q k n b h) (v : Visit r q b h j s) (earlier : j < h) :
    ∃ l, l ≤ h ∧ Next r.state q j l := by
  suffices found : ∀ a, j < a → a ≤ h → User r.state a q →
      ∃ l, l ≤ h ∧ Next r.state q j l from
    found h earlier (Nat.le_refl _) ⟨w.target.1,w.target.2.1⟩
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro lo hi user
    by_cases prior : ∃ c, j < c ∧ c < a ∧ User r.state c q
    · obtain ⟨c,left,right,visit⟩ := prior
      exact ih c right left (Nat.le_trans (Nat.le_of_lt right) hi) visit
    exact ⟨a,hi,v.active.user,lo,fun c left right visit => prior ⟨c,left,right,visit⟩,user,
      (w.stays a (Nat.le_trans v.lo (Nat.le_of_lt lo)) hi).trans (w.stays j v.lo v.hi).symm⟩

theorem Visit.later (v : Visit r q b h j s) (next : Next r.state q j l)
    (le : l ≤ h) (a : Active r l q t) : Visit r q b h l t :=
  ⟨Nat.le_trans v.lo (Nat.le_of_lt next.order),le,a⟩

theorem Visit.before (v : Visit r q b h j s) (w : Trace r q k n b h)
    (miss : ¬ Call large r.state q j) : j < h :=
  Nat.lt_of_le_of_ne v.hi (fun eq => miss (eq.symm ▸ w.target))

theorem Visit.issue (v : Visit r q b h j s) (w : Trace r q k n b h)
    (path : ProcessResults.Route s t) (code : Loaded t.external)
    (ip : t.RIP = pcAt pc) (site : pc ∈ syscallSites := by decide) :
    ∃ l, Quiet r q j l ∧ Visit r q b h l t ∧ Issued r q l t := by
  suffices go : ∀ d x u, h-x = d → Visit r q b h x u → ProcessResults.Route u t →
      ∃ l, Quiet r q x l ∧ Visit r q b h l t ∧ Issued r q l t from go _ _ _ rfl v path
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x u len here p
    have lower := Nat.le_trans w.low here.lo
    have upper := Nat.lt_of_le_of_lt here.hi w.high
    cases p with
    | nil =>
      rcases here.active.issue w.kernel w.cov w.pv lower upper code site ip with
        ⟨miss,retry⟩ | actual
      · obtain ⟨y,le,next⟩ := w.next here (here.before w miss)
        have again := retry y (Nat.le_trans le (Nat.le_of_lt w.high)) next
        have lt := next.order
        obtain ⟨l,empty,done⟩ := ih (h-y) (by omega) y _ rfl (here.later next le again) (.nil _)
        exact ⟨l,empty.prepend next miss,done⟩
      exact ⟨x,.refl,here,actual⟩
    | cons step tail =>
      obtain ⟨miss,advance⟩ := w.follow x lower upper _ _ here.active step
      obtain ⟨y,le,next⟩ := w.next here (here.before w miss)
      have lt := next.order
      rcases advance y (Nat.le_trans le (Nat.le_of_lt w.high)) next with again | after
      · obtain ⟨l,empty,done⟩ := ih (h-y) (by omega) y _ rfl (here.later next le again)
          (.cons step tail)
        exact ⟨l,empty.prepend next miss,done⟩
      obtain ⟨l,empty,done⟩ := ih (h-y) (by omega) y _ rfl (here.later next le after) tail
      exact ⟨l,empty.prepend next miss,done⟩

theorem Visit.exit (v : Visit r q b h j s) (w : Trace r q k n b h)
    (issued : Issued r q j s) (number : gpr s 0 = 25) : j = h := by
  have num : ProcessView.nr r.state j = 25 := congrArg BitVec.toNat (v.active.rax.trans number)
  refine Nat.le_antisymm v.hi (Nat.le_of_not_lt ?_)
  intro lt
  exact w.pv.exit q j (Nat.le_trans w.low v.lo) (Nat.lt_of_le_of_lt v.hi w.high) issued.call num
    h lt (Nat.le_of_lt w.high) ⟨w.target.1,w.target.2.1⟩ (w.stays j v.lo v.hi).symm

theorem Visit.resume (v : Visit r q b h j s) (w : Trace r q k n b h)
    (issued : Issued r q j s) (earlier : j < h)
    (number : gpr s 0 = 5 ∨ gpr s 0 = 28 ∨ gpr s 0 = 1) :
    ∃ l t, Next r.state q j l ∧ Visit r q b h l t ∧ t.RIP = BitVec.add s.RIP (2#64) ∧
      t.external = s.external ∧ stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 ∧
      gpr t 0 = (r.state l).cpu.GPR[0] := by
  obtain ⟨l,le,next⟩ := w.next v earlier
  have stable : ProcessView.nr r.state j ∈ ProcessTools.ordinaryCalls := by
    rw [ProcessView.nr,v.active.rax]
    rcases number with eq | eq | eq <;> rw [eq] <;> decide
  have noOut : ∀ a, ¬ ProcessView.output (r.state j) q a := by
    intro a
    rw [ProcessView.output,v.active.rax]
    rcases number with eq | eq | eq <;> rw [eq] <;> exact id
  obtain ⟨ret,active⟩ := issued.resume w.kernel w.cov w.pv (Nat.le_trans w.low v.lo)
    (Nat.le_trans le (Nat.le_of_lt w.high)) next stable noOut v.active.toSample
  refine ⟨l,_,next,v.later next le active,(issued.returned ret.regs).1,rfl,?_,?_,rfl⟩
  · change (r.state l).cpu.GPR[4] = gpr s 4
    rw [ret.regs.gpr 4 (by decide) (by decide)]
    exact (v.active.equal.regs.gpr 4).symm
  · change (r.state l).cpu.GPR[5] = gpr s 5
    rw [ret.regs.gpr 5 (by decide) (by decide)]
    exact (v.active.equal.regs.gpr 5).symm

end Harness.Proofs.ProcessWorkRun.Child
