import Kernel.Proofs.FamilyForkTameEndpoint
import Kernel.Proofs.AssemblyPidInitial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter pidOf PidHistory PidRun NewPid NewInSlot Origin)
open Kernel.Spec.Guarantees.Transport (live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {k n i t initial : Nat} {b a d model : PlatformState} {s : TraceStates} {R : Resume.Post}

def ChildSurvives (s : TraceStates) (c : Fin 16) (i t : Nat) :=
  ∀ r, i ≤ r → r ≤ t → live lm (s r) c → live lm (s t) c

omit [Kernel.Proofs.NetworkConfig] in
theorem PidEffect.survives (h : PidEffect c initial a d) (alive : live lm a c) :
    live lm d c := by
  cases h with
  | kept _ held | increment held _ _ _ _ _ =>
    have eq := (held c).1
    unfold FieldEq field at eq
    unfold live
    rw [eq]
    exact alive
  | publish _ _ _ after _ _ _ => exact .inl after

omit [Kernel.Proofs.NetworkConfig] in
theorem ChildSurvives.step (h : ChildSurvives s c i t)
    (effect : PidEffect c initial (s t) (s (t+1))) :
    ChildSurvives s c i (t+1) := by
  intro r lo hi alive
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact alive
  exact effect.survives (h r lo (Nat.le_of_lt_succ lt) alive)

structure Birth (s : TraceStates) (c : Fin 16) (i t : Nat) : Prop where
  quiet : ∀ r, i < r → r ≤ t → (s r).cpu.CPL ≠ 3
  others : ∀ u, u ≠ c → field (s (t+1)) u lm.procStateOff ≠ 0 → pidOf (s (t+1)) u < pidCounter (s i)
  issuer : ∃ (p : Fin 16) (f : Nat), f ≤ t ∧ p ≠ c ∧ Transport.entered pin s f p ∧
    regRax (s f).cpu = 22 ∧ field (s f) p lm.procCanForkOff ≠ 0 ∧
    (∀ u, f < u → u ≤ t+1 → (s u).cpu.CPL = 0) ∧
    field (s (t+1)) c 696 = field (s f) p lm.procPidOff

theorem PidEffect.advance (effect : PidEffect c (pidCounter (s i)) (s t) (s (t+1)))
    (roles : RoleStep (s t) (s (t+1))) (entry : PidHistory s i) (past : ChildSurvives s c i t)
    (birth : field (s t) c lm.procStateOff = 0 → live lm (s (t+1)) c → Birth s c i t)
    (occupied : ChildBirth.Step s t) (current : PidRun s t) : PidRun s (t+1) := by
  cases effect with
  | kept fr held =>
    exact current.kept roles fr (fun v => live_before (held v).1)
      (.of_fields occupied fun v alive _ => (held v).2 alive)
  | increment held _ _ cap inc _ =>
    exact current.advance roles (by omega) (by omega)
      (.of_fields occupied fun v alive _ => (held v).2 alive)
      fun v free now => (free_not_live free (live_before (held v).1 now)).elim
  | publish fr write free _ _ pid count =>
    have eq := heldPid fr
    have bound : pidCounter (s t) ≤ 0x7fffffff := current.bound.2
    apply current.advance roles (by omega) (by omega)
      (.of_fields occupied fun v _ _ => write.apart (by decide) (by decide) (by decide)
        (.inr (.inl (by decide))))
    intro v vacant now
    by_cases same : c = v
    · subst v
      have b := birth free now
      have alloc := entry.allocate b.quiet pid (by omega)
      have fresh : NewPid s t c := ⟨alloc.1,alloc.2,fun u ne used => by
        rw [pid]
        exact b.others u ne used⟩
      obtain ⟨p,f,ft,pc,entered,nr,cap,kernel,parent⟩ := b.issuer
      have earlier : NewInSlot s t c := by
        intro j jt seen alive
        rcases Nat.le_total j i with before | after
        · rw [pid]
          exact entry.past j before seen c alive
        exact (free_not_live free (past j after jt alive)).elim
      refine ⟨fresh,earlier,p,f,t,ft,Nat.lt_succ_self t,pc,entered,nr,cap,kernel,free,parent,fresh,?_⟩
      intro r lo hi
      have : r = t+1 := by omega
      subst r
      exact ⟨now,rfl⟩
    exact (free_not_live vacant (write.other (by decide) same now).1).elim

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
