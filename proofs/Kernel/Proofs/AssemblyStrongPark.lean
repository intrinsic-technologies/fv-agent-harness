import Kernel.Proofs.AssemblyStrongTick
import Kernel.Proofs.AssemblyRowPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick StrongCosted strongAfter familyPoll ScanStop AnswerStop)
open BootPair (VisitAt)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

def StrongParkTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k a c o =>
  ParkTick w e sig b k a c o ∧ RunIngress.PairedAll w e sig b k a c o

theorem StrongParkTick.strong {w e sig b k a c o} (h : StrongParkTick w e sig b k a c o) :
    StrongTick w e sig b k a c o :=
  ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩

def StrongParkCase (nr : Addr) : Prop :=
  ∀ {w e sig b u ret idle first n flag k x j a},
    ParkHandler w e sig b u ret idle first n flag k x j a →
    procWord (roundSlot first n) x.cpu.external 14 = nr →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (StrongParkTick w e sig b) m j a
      (ParkReturn w e sig b u ret idle flag nr j a m)

structure StrongParkCases : Prop where
  read : StrongParkCase 0
  write : StrongParkCase 1
  readv : StrongParkCase 2
  writev : StrongParkCase 3
  wait4 : StrongParkCase 24
  poll : StrongParkCase 30

theorem StrongParkCases.dispatch (cases : StrongParkCases)
    {w e sig b u ret idle first n flag k x j a}
    (p : ParkHandler w e sig b u ret idle first n flag k x j a) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (StrongParkTick w e sig b) m j a
      (ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m) := by
  obtain ⟨_,saved⟩ := p.entry.saved
  have eligible := saved.number
  simp only [Assembly.Slice.RetryNumber, List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with h | h | h | h | h | h
  · rw [h]
    exact cases.read p h
  · rw [h]
    exact cases.write p h
  · rw [h]
    exact cases.readv p h
  · rw [h]
    exact cases.writev p h
  · rw [h]
    exact cases.wait4 p h
  · rw [h]
    exact cases.poll p h

structure StrongParkLoop : Prop where
  handler : ∀ {w e sig b u ret idle first n flag k x},
    ParkEntry w e sig b u ret idle first n flag k x →
    ∃ m, 2 ≤ m ∧ Resume.PlanCost e sig (StrongTick w e sig b) m k x (fun j a =>
      k + m ≤ j ∧ ParkHandler w e sig b u ret idle first n flag k x j a)
  advance : ∀ {w e sig b u ret idle first n flag k x j a m l y},
    ParkHandler w e sig b u ret idle first n flag k x j a →
    ParkPrefix first n x.cpu.external → 0 < m →
    ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      j a m l y →
    StrongCosted w e sig b (ParkNext w e sig b x n) l y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k : Nat}

theorem StrongParkCases.resumeFrom (cases : StrongParkCases) (loop : StrongParkLoop)
    (p : ParkEntry w e sig b u ret idle first n flag k x)
    (prev : ParkPrefix first n x.cpu.external) :
    StrongCosted w e sig b (VisitAt w e sig b (familyPoll w e sig b)) k x := by
  obtain ⟨fuel,eq⟩ : ∃ f, 16 * alive x + (16 - n) = f := ⟨_,rfl⟩
  induction fuel using Nat.strongRecOn generalizing u ret idle first n flag k x with
  | ind fuel ih =>
    obtain ⟨_,lo,start⟩ := loop.handler p
    apply strongAfter start (by omega)
    rintro j a ⟨_,entry⟩
    obtain ⟨m,pos,body⟩ := cases.dispatch entry
    apply strongAfter (body.map (Q := StrongTick w e sig b) fun _ _ _ _ _ step => StrongParkTick.strong step) pos
    intro l y out
    obtain ⟨c,more,step⟩ := loop.advance entry prev pos out
    suffices ∃ d, Resume.PlanCost e sig (StrongTick w e sig b) (c+d) l y
        (VisitAt w e sig b (familyPoll w e sig b)) by
      obtain ⟨_,plan⟩ := this
      exact ⟨_,by omega,plan⟩
    apply Cost.bindVariable step
    rintro t z (visit | ⟨u',ret',idle',first',d,flag',hit,miss,progress⟩)
    · exact ⟨0,.here visit⟩
    have smaller : 16 * alive z + (16 - d) < fuel := by
      have bound := p.lt
      have bound' := hit.lt
      omega
    obtain ⟨_,_,tail⟩ := ih _ smaller hit miss rfl
    exact ⟨_,tail⟩

theorem StrongParkCases.finishScan (cases : StrongParkCases) (loop : StrongParkLoop) {w e sig b k x}
    (h : StrongCosted w e sig b (ScanStop w e sig b) k x) :
    StrongCosted w e sig b (VisitAt w e sig b (familyPoll w e sig b)) k x := by
  obtain ⟨c,pos,start⟩ := h
  suffices ∃ d, Resume.PlanCost e sig (StrongTick w e sig b) (c+d) k x
      (VisitAt w e sig b (familyPoll w e sig b)) by
    obtain ⟨_,plan⟩ := this
    exact ⟨_,by omega,plan⟩
  apply Cost.bindVariable start
  rintro l y (visit | ⟨_,_,_,_,_,_,entry,miss⟩)
  · exact ⟨0,.here visit⟩
  obtain ⟨_,_,tail⟩ := cases.resumeFrom loop entry miss
  exact ⟨_,tail⟩

def StrongAnswerTail : Prop :=
  ∀ {w e sig b k i l y}, AnswerStop w e sig b k i l y →
    StrongCosted w e sig b (ScanStop w e sig b) l y

theorem StrongParkCases.finishAnswer (cases : StrongParkCases) (loop : StrongParkLoop)
    (tail : StrongAnswerTail) {w e sig b k i l y} (out : AnswerStop w e sig b k i l y) :
    StrongCosted w e sig b (VisitAt w e sig b (familyPoll w e sig b)) l y :=
  cases.finishScan loop (tail out)

end Kernel.Proofs.Direct.RunGuardCold
