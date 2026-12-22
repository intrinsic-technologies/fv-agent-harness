import Kernel.Proofs.ChildRowRead
import Kernel.Proofs.ChildRowReadSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (row headOp countOp)
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b start a c : PlatformState}
  {j t n : Nat} {p : Fin 16} {o : StepObs} {x : View}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {C : Prop} {K : Addr → Prop}

def ReadFacts (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (j : Nat) (start : PlatformState) : Check := fun t a c o =>
  (∀ b, traceWith e sig b j = start → CoveredPrefix e sig b j →
    ReadRows w e sig b p t a c o) ∧
  LocalRowEdge w e sig j start t a c o ∧ Decrease p t a c o

theorem ReadFacts.commit (h : ReadFacts w e sig p j start t a c o)
    (check : ReadCheck C K J w e sig t a c o)
    (slot : SlotEdge C (fun _ => False) J w e sig t a c o) :
    CommitCheck C K J w e sig p j start t a c o :=
  ⟨⟨⟨check,h.1⟩,slot⟩,h.2⟩

private theorem ReadFacts.framed
    (boot : ∀ b, ReadRows w e sig b p t a c o)
    (fr : Frame FsRun.Records a.cpu.external c.cpu.external) :
    ReadFacts w e sig p j start t a c o := by
  refine ⟨fun b _ _ => boot b,?_,?_⟩
  · rintro b _ _ rfl rfl q
    exact .inl (recordsQuiet fr)
  · rintro s rfl rfl q ne
    exact (ne (recordsQuiet (p := q) fr).cnt).elim

theorem ReadFacts.pause (irq : SlotModel.Trap.Interruption w e sig t a c o) :
    ReadFacts w e sig p j start t a c o :=
  .framed (fun _ => ReadRows.pause irq)
    (SlotModel.FaultDispatch.AvoidTrap.pauseFrame (fun _ hp => FsRun.Records.input hp) irq)

theorem ReadFacts.silent
    (fr : Frame FsRun.Records a.cpu.external c.cpu.external) (pc : a.cpu.RIP ≠ 0x20265b) :
    ReadFacts w e sig p j start t a c o :=
  .framed (fun _ => ReadRows.silent fr pc) fr

private theorem ReadFacts.store (reg : x.regs[12] = Pipe.countAddr p)
    (step : SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x20265b headOp ∨
      SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x202660 countOp)
    (actual : ∀ b, traceWith e sig b j = start → CoveredPrefix e sig b j → Consume w e sig b t p)
    (le : ∀ s : TraceStates, s t = a → s (t+1) = c → word s p (t+1) 16 ≤ word s p t 16) :
    ReadFacts w e sig p j start t a c o := by
  refine ⟨?_,?_,?_⟩
  · intro b here covered
    apply ReadRows.pair
    refine .inr ⟨⟨D,J,x,reg,step⟩,?_⟩
    rintro q rfl
    exact Consume.boot (actual b here covered)
  · intro b here covered atA atC q
    by_cases eq : q = p
    · subst q
      exact .inr ⟨trivial,.inr (.inr (actual b here covered))⟩
    rw [← atA,← atC] at step
    exact .inl (storeOther reg step eq)
  intro s atA atC q ne
  by_cases eq : q = p
  · subst q
    exact ⟨Nat.lt_of_le_of_ne (le s atA atC) ne,rfl⟩
  rw [← atA,← atC] at step
  exact (ne (storeOther reg step eq).cnt).elim

theorem ReadFacts.head (step : HeadStep w e sig p n t a c o)
    (actual : ∀ b, traceWith e sig b j = start → CoveredPrefix e sig b j → Consume w e sig b t p) :
    ReadFacts w e sig p j start t a c o := by
  obtain ⟨_,_,_,h,reg,v,pos,le,cap⟩ := step
  refine .store reg (.inl h) actual ?_
  rintro s rfl rfl
  exact Nat.le_of_eq (headRetired (s := s) h reg v pos le cap).2.2.2.2.2.cnt

theorem ReadFacts.lower (step : CountStep w e sig p n t a c o)
    (actual : ∀ b, traceWith e sig b j = start → CoveredPrefix e sig b j → Consume w e sig b t p) :
    ReadFacts w e sig p j start t a c o := by
  obtain ⟨_,_,_,h,reg,len,le⟩ := step
  refine .store reg (.inr h) actual ?_
  rintro s rfl rfl
  rw [(countRetired (s := s) h reg len le).2.2.2.2.cnt]
  exact Nat.sub_le _ _

end Kernel.Proofs.Direct.ChildRow
