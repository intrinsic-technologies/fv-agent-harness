import Kernel.Proofs.UserRunOutcome
import Kernel.Proofs.IngressRunStages

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution RunSecurity RunIngress
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {I : Invariant} {J : Strengthening} {w : InitialWorld} {e : PlatformEnv}
  {rx : Rx} {sig : SignalSchedule} {k : Nat} {b x y : PlatformState}
  {i : Fin 16} {t u : BusCpu} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem excluded_cases (hp : Excluded p) :
    c6iMetalLayout.nicDma.contains p ∨ NmiFrameBytes awsInterruptProfile p := by
  rcases hp with ⟨dma,_⟩ | ⟨stack,lo⟩ | ⟨lo,hi,_⟩
  · exact .inl dma
  · exact .inr ⟨lo,stack.2⟩
  · change 0x1605000 ≤ p.toNat at lo
    change p.toNat < 0x1606000 at hi
    left
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem excluded_hidden (i : Fin 16) (hp : Excluded p) : UserInstr.Hidden i p := by
  rcases excluded_cases hp with dma | nmi
  · exact .inr (.inl dma)
  change 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 at nmi
  refine .inl (.inl (.inr (.inl ⟨?_,?_⟩)))
  · change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    omega
  · change ¬ (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069)
    omega

structure IngressInput (i : Fin 16) (x y : PlatformState) : Prop where
  cpu : {x.cpu with external := y.cpu.external} = y.cpu
  clock : x.tsc = y.tsc
  index : x.stepNum = y.stepNum
  view : UserInstr.Visible i x.cpu.external y.cpu.external

theorem ingress_input (i : Fin 16) (pair : Pair J w e rx sig b k x y) (user : x.cpu.CPL = 3)
    (back : SameBacking y.cpu.external x.cpu.external) :
    IngressInput i (raiseSignal (sig k) x) (raiseSignal (sig k) y) := by
  have l := raised_fields (sig k) x
  have r := raised_fields (sig k) y
  refine ⟨?_,(l.2.1.trans pair.clockL).trans (r.2.1.trans pair.clockR).symm,
    (l.2.2.1.trans pair.indexL).trans (r.2.2.1.trans pair.indexR).symm,?_⟩
  · have cpu := congrArg (raiseCpuSignal (sig k)) (pair.user user)
    rcases eq : sig k with _ | (_ | _) <;> rw [eq] at cpu <;> exact cpu
  · rw [l.2.2.2.2.1,r.2.2.2.2.1]
    exact visible (S := Excluded) (fun _ => excluded_hidden i) back
      (fun p hp => (pair.ram.1 p hp).symm)

omit [Kernel.Proofs.NetworkConfig] in
theorem IngressInput.gap (h : IngressInput i x y)
    (g : UserGap e (replaceRam x y.cpu.external)) (rx : Rx) : UserGap (withRx e rx) y := by
  unfold UserGap cpuStep
  rw [← h.clock,← h.index,← h.cpu]
  exact g

omit [Kernel.Proofs.NetworkConfig] in
theorem IngressInput.next (h : IngressInput i x y)
    (step : BusStep e (replaceRam x y.cpu.external) u) (rx : Rx) :
    BusStep (withRx e rx) y u := by
  unfold BusStep
  rw [← h.clock,← h.index,← h.cpu]
  exact step

theorem Retired.ingress (h : Retired w e sig k x i t) (hw : valid w)
    (pair : Pair J w e rx sig b k x y) (user : x.cpu.CPL = 3)
    (back : SameBacking y.cpu.external x.cpu.external) :
    ∃ u, BusStep (withRx e rx) (raiseSignal (sig k) y) u ∧ Twin x y t u := by
  have pre := ingress_input i pair user back
  obtain ⟨v,step,rel⟩ := h.compare pre.view
  rw [(raised_fields (sig k) x).2.2.2.2.1,(raised_fields (sig k) y).2.2.2.2.1] at rel
  refine ⟨v,pre.next step rx,rel.cpu,rel.uart,rel.stores,?_⟩
  intro p
  by_cases hp : Excluded p
  · rcases excluded_cases hp with dma | nmi
    · exact .inr ⟨h.writes.nic p (.inl dma),rel.frame p (nic_away hw (.inl dma))⟩
    · exact rel.ist p nmi
  · exact .inl (rel.bytes p (pair.ram.1 p hp))

theorem Attempt.ingress (h : Attempt w e sig k x i) (hw : valid w)
    (pair : Pair J w e rx sig b k x y) (user : x.cpu.CPL = 3)
    (back : SameBacking y.cpu.external x.cpu.external) :
    (retiredMemory e (raiseSignal (sig k) x)).isSome =
      (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome := by
  rcases h with ⟨gap,again⟩ | ⟨_,r⟩
  · have pre := ingress_input i pair user back
    have other := pre.gap (again _ pre.view) rx
    rw [(gap_fails gap).1,(gap_fails other).1]
  · obtain ⟨v,step,_⟩ := r.ingress hw pair user back
    rw [r.step.ram,step.ram]
    rfl

theorem Attempt.stage_user (h : Attempt w e sig k x i)
    (ctx : Context I (Stage J) w e rx sig b k x y) (user : x.cpu.CPL = 3) :
    (retiredMemory e (raiseSignal (sig k) x)).isSome =
      (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome :=
  h.ingress ctx.left.initial.1 ctx.pair user ctx.pair.extra.backing

theorem Retired.stage_twin (r : Retired w e sig k x i t)
    (ctx : Context I (Stage J) w e rx sig b k x y) (user : x.cpu.CPL = 3)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) : Twin x y t u := by
  obtain ⟨v,step,rel⟩ := r.ingress ctx.left.initial.1 ctx.pair user ctx.pair.extra.backing
  exact bus_unique step right ▸ rel

end Kernel.Proofs.Direct.UserRun
