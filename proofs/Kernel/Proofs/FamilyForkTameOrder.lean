import Kernel.Proofs.FamilyForkTameWaiting
import Kernel.Proofs.FamilyForkTameStrong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter PidRun)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c v : Fin 16}
  {k n initial : Nat} {b a d model : PlatformState} {o : StepObs} {R : Resume.Post}

theorem SuccessTameTick.otherRoles (h : SuccessTameTick w e sig model p c initial k a d o)
    (hw : valid w) (ne : v ≠ c) :
    Frame (Window (0x20d210 + 912*v.val + 688) 28) a.cpu.external d.cpu.external := by
  refine h.log.frame hw ?_ (fun _ hit => .inr (.inr (.inr (.inl ⟨v,hit⟩))))
  intro q hit
  refine ⟨.inl (.inl (.inl ⟨v,hit⟩)),?_,?_,?_⟩
  all_goals
    have diff : v.val ≠ c.val := fun eq => ne (Fin.ext eq)
    unfold Window at hit
  · rintro (bad | bad | bad) <;> (try unfold Window at bad) <;> omega
  · unfold ForkTame.stateWord Window
    omega
  · unfold Window
    omega

theorem SuccessTameTick.otherWords (h : SuccessTameTick w e sig model p c initial k a d o)
    (hw : valid w) (ne : v ≠ c) :
    Kill.stateWord d.cpu.external v = Kill.stateWord a.cpu.external v ∧
    Kill.pidWord d.cpu.external v = Kill.pidWord a.cpu.external v ∧
    Kill.parentWord d.cpu.external v = Kill.parentWord a.cpu.external v := by
  have read (i : Nat) (lo : 688 ≤ i) (hi : i ≤ 712) :
      memLoad d.cpu.external (fieldAddr v i) 32 = memLoad a.cpu.external (fieldAddr v i) 32 := by
    refine (h.otherRoles hw ne).load ?_
    unfold Inside Window
    rw [field_nat v (by omega)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  exact ⟨read 688 (by decide) (by decide),read 692 (by decide) (by decide),
    read 696 (by decide) (by decide)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem PidEffect.monotone (h : PidEffect c initial a d) :
    (Kill.nextPid a.cpu.external).toNat ≤ (Kill.nextPid d.cpu.external).toNat := by
  change pidCounter a ≤ pidCounter d
  cases h with
  | kept fr _ | publish fr _ _ _ _ _ _ => rw [heldPid fr]; exact Nat.le_refl _
  | increment _ _ _ _ inc _ => rw [inc]; omega

theorem SuccessTameTick.distinct (h : SuccessTameTick w e sig model p c initial k a d o)
    (hw : valid w) (old : Kill.DistinctPids a.cpu.external)
    (prior : ∀ u, u ≠ c → Kill.stateWord a.cpu.external u ≠ 0 →
      (Kill.pidWord a.cpu.external u).toNat < initial) : Kill.DistinctPids d.cpu.external := by
  have kept (u : Fin 16) (ne : u ≠ c) (used : Kill.stateWord d.cpu.external u ≠ 0) :
      Kill.stateWord a.cpu.external u ≠ 0 ∧ Kill.pidWord d.cpu.external u = Kill.pidWord a.cpu.external u := by
    obtain ⟨st,num,_⟩ := h.otherWords hw ne
    exact ⟨fun free => used (st.trans free),num⟩
  have child (u : Fin 16) (ne : u ≠ c) (used : Kill.stateWord d.cpu.external u ≠ 0)
      (born : Kill.stateWord d.cpu.external c ≠ 0)
      (same : Kill.pidWord d.cpu.external u = Kill.pidWord d.cpu.external c) : False := by
    obtain ⟨present,num⟩ := kept u ne used
    rcases h.order born with ⟨st,pid,_⟩ | ⟨_,fresh,_⟩
    · exact ne (old u c present (fun free => born (st.trans free))
        (num.symm.trans (same.trans pid)))
    · rw [← same,num] at fresh
      exact (Nat.ne_of_lt (prior u ne present)) fresh
  intro i j left right eq
  by_cases li : i = c
  · subst i
    by_cases rj : j = c
    · exact rj.symm
    exact (child j rj right left eq.symm).elim
  by_cases rj : j = c
  · subst j
    exact (child i li left right eq).elim
  obtain ⟨pi,ni⟩ := kept i li left
  obtain ⟨pj,nj⟩ := kept j rj right
  exact old i j pi pj (ni.symm.trans (eq.trans nj))

theorem SuccessTameTick.family (h : SuccessTameTick w e sig model p c initial k a d o)
    (hw : valid w) (ne : p ≠ c) (bound : (Kill.pidWord a.cpu.external p).toNat < initial)
    (prior : ∀ u, u ≠ c → Kill.stateWord a.cpu.external u ≠ 0 →
      (Kill.pidWord a.cpu.external u).toNat < initial)
    (before : Kill.Family a.cpu.external) : Kill.Family d.cpu.external := by
  refine ⟨?_, h.distinct hw before.unique prior⟩
  have caller := (h.otherWords hw ne).2.1
  intro i used
  have held (st : Kill.stateWord d.cpu.external i = Kill.stateWord a.cpu.external i)
      (idEq : Kill.pidWord d.cpu.external i = Kill.pidWord a.cpu.external i)
      (pp : Kill.parentWord d.cpu.external i = Kill.parentWord a.cpu.external i) :
      (Kill.stateWord d.cpu.external i = 1 ∨ Kill.stateWord d.cpu.external i = 2 ∨
        Kill.stateWord d.cpu.external i = 3) ∧
      (Kill.parentWord d.cpu.external i).toNat < (Kill.pidWord d.cpu.external i).toNat ∧
      (Kill.pidWord d.cpu.external i).toNat < (Kill.nextPid d.cpu.external).toNat := by
    rw [st,idEq,pp]
    obtain ⟨state,age,cap⟩ := before i (fun eq => used (st.trans eq))
    exact ⟨state,age,Nat.lt_of_lt_of_le cap h.pid.monotone⟩
  by_cases same : i = c
  · subst i
    rcases h.order used with ⟨st,idEq,pp⟩ | ⟨run,idEq,pp,next⟩
    · exact held st idEq pp
    · refine ⟨.inl run,?_,?_⟩
      · rw [pp,caller,idEq]
        exact bound
      · change (Kill.pidWord d.cpu.external c).toNat < pidCounter d
        rw [idEq,next]
        exact Nat.lt_succ_self _
  obtain ⟨st,idEq,pp⟩ := h.otherWords hw same
  exact held st idEq pp

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
