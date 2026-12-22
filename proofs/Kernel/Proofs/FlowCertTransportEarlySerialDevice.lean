import Kernel.Proofs.FlowCertTransportEarlySerialPlan

namespace Kernel.Proofs.Direct.NetRun.Early.Serial
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open Kernel.Proofs.Direct.Console
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Nat} {b : PlatformState} {op : Op} {P : Check} {R : Resume.Post}

omit [Kernel.Proofs.NetworkConfig] in
theorem avoid (atSite : op.At (input e b)) : OutsideEntry b.cpu.RIP := by
  unfold OutsideEntry
  cases op with
  | setup p v =>
    have pin : Setup b.cpu.RIP p v := atSite.1
    generalize b.cpu.RIP = pc at pin ⊢
    cases pin <;> decide
  | send =>
    rw [show b.cpu.RIP = KernelLinkMap.pinned.uartTxWritePc from atSite.1]
    decide
  | poll =>
    rw [show b.cpu.RIP = KernelLinkMap.pinned.uartStatusPollPc from atSite.1]
    decide

theorem scheduled (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e b)
    (map : Mapped (input e b)) (site : op.At (input e b))
    (pause : ∀ {k a c o}, Pause w e sig k a c o → P k a c o)
    (step : ∀ {k a c o}, Delayed w e sig i b k a →
      Serviced op w e (raiseSignal (sig k) a) c o → P k a c o ∧ R (k+1) c) :
    PlanCost e sig P 1 i b R := by
  unfold PlanCost
  have skip {k a} (h : Delayed w e sig i b k a) : OutsideEntry a.cpu.RIP := by
    rw [show a.cpu.RIP = b.cpu.RIP from h.matchView.pc]
    exact avoid site
  refine Live.single (G := Resume.Eligible sig) (I := Delayed w e sig i b)
    ⟨.zero _ _,pre,map,.refl _,.refl _⟩ ?_ ?_
  · intro k a _ _ h blocked
    have raised := h.ready.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨atSite,mapped⟩ := h.raised site
    obtain ⟨c,o,svc⟩ := retire atSite raised clear mapped
    obtain ⟨check,post⟩ := step h svc
    have flags : c.cpu.RFLAGS = (raiseSignal (sig k) a).cpu.RFLAGS := by
      cases op <;> exact svc.flags
    have same := flags.trans ((congrArg View.flags (view_raise (sig k) a)).trans h.matchView.flags)
    have budget : Frame BudgetBytes a.cpu.external c.cpu.external := by
      have fr := svc.frame
      rw [(raised_fields (sig k) a).2.2.2.2.1] at fr
      apply fr.mono
      intro p hp
      refine ⟨Inputs.stable h.ready.cpu.world (BudgetBytes.input hp),?_⟩
      change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
      unfold BudgetBytes Window at hp
      omega
    exact ⟨c,o,svc.step,⟨⟨check,(skip h).1⟩,(skip h).2,budget⟩,⟨post,congrArg dfBit same⟩,fun p => svc.pending.symm.trans p⟩
  · intro k a _ _ h go
    have ha := h.ready
    have ip : a.cpu.RIP = b.cpu.RIP := h.matchView.pc
    have text : inText a.cpu.RIP := ip.symm ▸ (show inText b.cpu.RIP from site.text)
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context text
      ha.precise ha.dma ha.bar go
    exact ⟨_,c,Kept.detour ha trip (skip h) (pause (.enter ha trip)) (pause (.leave ha trip)),
      h.resume trip,trip.consumes⟩

open Console.Leaf in
theorem Leaf.plan {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
    {i : Nat} {b₀ b : PlatformState} {hv : Bool}
    (he : EnvValid c6iMetalLayout e) (start : Position w e sig b₀ i b)
    (ip : b.cpu.RIP = 0x208aec) (leaf : b.cpu.GPR[0].setWidth 32 = 1)
    (hyper : Hypervisor e hv) :
    PlanCost e sig (Report.Check dest w e sig b₀) 1 i b
      (Result w e sig b₀ hv i b) := by
  unfold PlanCost
  have skip {k a} (d : Delayed w e sig i b k a) : OutsideEntry a.cpu.RIP := by
    unfold OutsideEntry
    rw [show a.cpu.RIP = 0x208aec from d.matchView.pc.trans ip]
    decide
  refine Live.single (G := Resume.Eligible sig) (I := Delayed w e sig i b)
    ⟨.zero _ _,start.ready,start.map,.refl _,.refl _⟩ ?_ ?_
  · intro k a _ _ d blocked
    have raised := d.ready.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have ax : (view a).regs[0].setWidth 32 = 1 := by rw [d.matchView.regs]; exact leaf
    obtain ⟨c,o,r,h,bit,post,carry⟩ := Console.Leaf.measure d.ready (d.matchView.pc.trans ip) ax hyper clear
    have flags : c.cpu.RFLAGS = a.cpu.RFLAGS := h.witness.result.flags
    exact ⟨c,o,h.witness.edge,⟨⟨.inr ⟨r,h⟩,(skip d).1⟩,(skip d).2,
      h.kept.1.mono fun _ hp => Inputs.stable d.ready.cpu.world (BudgetBytes.input hp)⟩,
      ⟨h.result post bit d start,congrArg dfBit (flags.trans d.matchView.flags)⟩,carry⟩
  · intro k a _ _ d go
    have ha := d.ready
    have pc : a.cpu.RIP = 0x208aec := d.matchView.pc.trans ip
    have text : inText a.cpu.RIP := pc.symm ▸ Console.Leaf.bytes.1
    obtain ⟨x,c,o,v,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context text
      ha.precise ha.dma ha.bar go
    have left : Report.Check dest w e sig b₀ k a x o := .inl (.inr (.inl (.enter ha trip)))
    have right : Report.Check dest w e sig b₀ (k+1) x c v := .inl (.inr (.inl (.leave ha trip)))
    exact ⟨_,c,Kept.detour ha trip (skip d) left right,d.resume trip,trip.consumes⟩

end Kernel.Proofs.Direct.NetRun.Early.Serial
