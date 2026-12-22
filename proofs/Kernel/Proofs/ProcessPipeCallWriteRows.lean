import Kernel.Proofs.ProcessPipeCallWriteStore
import Kernel.Proofs.ProcessPipeCallConsume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Proofs.Direct.ProcessRings (Quiet HeadSite PutAt RaiseAt RowEdge)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {p : Fin 16} {t k d n : Nat} {a c b : PlatformState} {o : StepObs} {m : Ram}
  {s : TraceStates}

def WriteRows (p : Fin 16) : Check := fun t a c _ =>
  ∀ s : TraceStates, s t = a → s (t+1) = c → ∀ q,
    (Quiet s t q ∧ ¬ HeadSite s t q) ∨ (row q = p ∧ (PutAt s t q ∨ RaiseAt s t q))

theorem WriteRows.edge (h : WriteRows p (k+d) a c o) (atA : s (k+d) = a)
    (atC : s (k+d+1) = c) : RowEdge (Consume w e sig b) s k d := by
  intro q _
  rcases h s atA atC q with quiet | ⟨_,put | raised⟩
  · exact .inl quiet
  · exact .inr (.inl put)
  · exact .inr (.inr (.inl raised))

inductive WriteEffect (p : Fin 16) (n : Nat) (m : Ram) (t : Nat) (a c : PlatformState)
    (o : StepObs) : Prop where
  | still : (∀ s : TraceStates, s t = a → s (t+1) = c → ∀ q,
      Quiet s t q ∧ ¬ HeadSite s t q) → WriteEffect p n m t a c o
  | put {i : Nat} {r : Ram} {v : BitVec 8} :
      a.cpu.CPL = 0 → a.cpu.RIP = 0x2028a2 → i < n →
      Pipe.WriteBytes p m i r → Frame FsRun.Records r a.cpu.external →
      Frame FsRun.Records (memStore r (tailAt m p i) v) c.cpu.external →
      WriteEffect p n m t a c o
  | raise {r : Ram} :
      a.cpu.CPL = 0 → a.cpu.RIP = 0x2028b4 → a.cpu.GPR[0] = Pipe.countAddr p →
      Pipe.WriteBytes p m n r → Frame FsRun.Records r a.cpu.external →
      Frame FsRun.Records (Pipe.writeRam p n m r) c.cpu.external →
      WriteEffect p n m t a c o

theorem WriteEffect.pause (irq : Trap.Interruption w e sig t a c o) :
    WriteEffect p n m t a c o := by
  apply WriteEffect.still
  rintro s rfl rfl q
  exact ⟨pauseQuiet irq q,fun site => pauseNotStore irq (.inl ⟨site.2.1,site.2.2.2⟩)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem WriteEffect.rows (h : WriteEffect p n m t a c o)
    (room : (Pipe.count m p).toNat + n ≤ 4096) : WriteRows p t a c o := by
  rintro s rfl rfl q
  cases h with
  | still all => exact .inl (all s rfl rfl q)
  | @put i r v priv pc lt written pre post =>
    by_cases eq : row q = p
    · subst p
      exact .inr ⟨rfl,.inl ⟨priv,pc,putOfStore written (by omega) pre post⟩⟩
    have ptr := Pipe.count_nat p
    have data := Pipe.data_nat p
    unfold tailAt at post
    have addr := Pipe.ring_nat p (Pipe.head m p + Pipe.count m p) i
    have fr := singleStore pre post (by omega)
    exact .inl ⟨writeOther fr (by omega) (by omega) eq,fun site =>
      absurd (pc.symm.trans site.2.1) (by decide)⟩
  | @raise r priv pc reg written pre post =>
    by_cases eq : row q = p
    · subst p
      refine .inr ⟨rfl,.inr ⟨priv,pc,?_,raiseOfStore written room pre post⟩⟩
      rw [reg,baseEq]
      rfl
    have ptr := Pipe.count_nat p
    have data := Pipe.data_nat p
    unfold Pipe.writeRam at post
    have fr := singleStore pre post (by omega)
    exact .inl ⟨writeOther fr (by omega) (by omega) eq,fun site =>
      absurd (pc.symm.trans site.2.1) (by decide)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
