import Kernel.Proofs.RunServiceProgrammed
import Kernel.Proofs.RunServiceCommand

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {cfg : Ena.Config} {m n : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}
  {d z y : Ena.Device} {i : Ena.Input}

structure ControlSafe (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Prop extends
    Programmed cfg s.nic s.ram where
  ids : RxId s.nic
  targets : DmaRun.ControlTargets s i

theorem Programmed.control (a : Programmed cfg s.nic s.ram) (ids : RxId s.nic) (i : Ena.Input) :
    ControlSafe s i :=
  ⟨a,ids,.registered s i a.read a.admin a.aenq⟩

structure ControlPost (d z : Ena.Device) : Prop where
  effect : CommandEffect {d with ctrl := {d.ctrl with adminTail := z.ctrl.adminTail}} z
  same : z.ctrl.adminTail ≠ none → z.ctrl.adminTail = d.ctrl.adminTail ∧ z.adminHead = d.adminHead

theorem ControlPost.refl (d : Ena.Device) : ControlPost d d :=
  ⟨.refl _,fun _ => ⟨rfl,rfl⟩⟩

theorem ControlPost.tx (p : ControlPost d z) (h : EgressRun.TxProgrammed d) :
    EgressRun.TxProgrammed z :=
  p.effect.tx ⟨h.queue,h.latch,h.stopped⟩

theorem ControlPost.command (p : ControlPost d z)
    (h : ∀ tail, d.ctrl.adminTail = some tail → CommandAt d.adminHead m tail) :
    ∀ tail, z.ctrl.adminTail = some tail → CommandAt z.adminHead m tail := by
  intro tail hit
  obtain ⟨eq,head⟩ := p.same (by rw [hit]; intro h; contradiction)
  rw [head]
  exact h tail (eq.symm.trans hit)

theorem ControlSafe.dispatched (p : ControlSafe s i) :
    ControlPost s.nic (NicBar.adminPhase s i).nic := by
  simp only [NicBar.adminPhase]
  split
  · rename_i tail hit
    split
    · let t := withCtrl s {s.nic.ctrl with adminTail := none}
      have out := CommandEffect.admin t i p.ids p.admin (tail := tail) (p.command tail hit)
      have clear : (adminNotify i t tail).nic.ctrl.adminTail = none := out.door
      change ControlPost s.nic (adminNotify i t tail).nic
      refine ⟨?_,fun ne => (ne clear).elim⟩
      rw [clear]
      exact out
    · exact .refl _
  · exact .refl _

theorem ControlPost.events (p : ControlPost d s.nic) (i : Ena.Input) :
    ControlPost d (NicBar.eventSuffix s i).nic := by
  have front : ControlPost d (NicBar.offerEvent s i).nic := by
    simp only [NicBar.offerEvent]
    repeat' split
    all_goals
      exact ⟨⟨p.effect.queue,p.effect.pool,p.effect.pending,p.effect.backlog,
          p.effect.enabled,p.effect.read,p.effect.door,
          fun x => ⟨(p.effect.tx x).queue,(p.effect.tx x).latch,(p.effect.tx x).stopped⟩⟩,p.same⟩
  unfold NicBar.eventSuffix
  rcases DmaRun.send_effect (NicBar.offerEvent s i) i with eq | ⟨up,_,eq⟩
  · rw [eq]; exact front
  · rw [eq]
    exact ⟨⟨front.effect.queue,front.effect.pool,front.effect.pending,front.effect.backlog,
      front.effect.enabled,front.effect.read,front.effect.door,
      fun x => ⟨(front.effect.tx x).queue,(front.effect.tx x).latch,
        (front.effect.tx x).stopped⟩⟩,front.same⟩

theorem ControlSafe.post (p : ControlSafe s i) :
    ControlPost s.nic (serviceControl s i).nic := by
  have rd : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,p.read]
  rw [NicBar.control_split,rd]
  exact p.dispatched.events i

theorem ControlSafe.programmedTx (p : ControlSafe s i) :
    EgressRun.TxProgrammed (serviceControl s i).nic :=
  p.post.tx p.tx

structure IoSafe (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) : Prop where
  control : ControlSafe (handled cfg d m) i
  tx : DmaRun.TxGeometry (prepareService cfg d m i (barEvents cfg m)).nic

theorem ControlSafe.io (p : ControlSafe (handled cfg d m) i) : IoSafe cfg d m i :=
  ⟨p,(EgressRun.TxProgrammed.prepare (d := d) p.programmedTx).geometry⟩

end Kernel.Proofs.Direct.RunService
