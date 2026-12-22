import Kernel.Proofs.NetRunTestLive
import Kernel.Proofs.SysTransitionReadsMemory

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunSecurity (replaceRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {o : StepObs} {m : Ram} {k : Nat} {pc p : Addr} {op : Form}

def LowRead (op : Form) : Prop :=
  ∀ (x : View) (r : Ram), Frame (fun q => q.toNat < 2^30) x.ram r →
    op.guard x → op.guard {x with ram := r} ∧
      ∀ sample, op.eval {x with ram := r} sample = op.eval x sample

theorem LowRead.probe {code len bits am v}
    (bound : Inside FlowCert.Dma p (bits/8)) :
    LowRead (SlotModel.NetRun.probe p code len bits am v) := by
  intro x r fr g
  have off : Inside (fun q => q.toNat < 2^30) p (bits/8) := by
    apply bound.mono
    intro q dma
    change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000 at dma
    omega
  change IngressFilter.Low x.ram (x.ea am len) p (bits/8) at g
  refine ⟨⟨g.eq,g.bounds,?_⟩,fun _ => ?_⟩
  · intro j hj
    change (peek r (p + BitVec.ofNat 64 j)).isSome = true
    rw [fr _ (off.byte j hj)]
    exact g.present j hj
  · simp only [SlotModel.NetRun.probe,fr.load (n := bits) off]

variable [Kernel.Proofs.NetworkConfig]

theorem sampledReplay (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (s : SlotModel.NetRun.Sampled w e sig pc op k a c o) (low : LowRead op)
    (same : AgreeOutside (c6iMetalLayout.slotRange 0).contains m
      (raiseSignal (sig k) a).cpu.external) :
    StepResultAgreesOutside (c6iMetalLayout.slotRange 0).contains
      (Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) a))
      (Kernel.Proofs.Checked.Platform.step e (replaceRam (raiseSignal (sig k) a) m)) ∧
    ∃ l r, retiredMemory e (raiseSignal (sig k) a) = some l ∧
      retiredMemory e (replaceRam (raiseSignal (sig k) a) m) = some r ∧
      AgreeOutside (c6iMetalLayout.slotRange 0).contains l r := by
  letI : Bindings := bindAt e (raiseSignal (sig k) a)
  have ha := s.ready.raise (sig k)
  have cpu := ha.cpuInput s.clear
  have fr : Frame (fun q => q.toNat < 2^30) (raiseSignal (sig k) a).cpu.external m := by
    intro q hq
    apply same
    intro slot
    have := UserState.slot_high (s := 0) slot
    omega
  have guard : op.guard (view (raiseSignal (sig k) a)) := by rw [view_raise]; exact s.guard
  obtain ⟨otherGuard,eq⟩ := low _ m fr guard
  let start := input e (raiseSignal (sig k) a)
  let bus : Uart.Bus := ⟨m,e.uartStatus (raiseSignal (sig k) a).stepNum,[],[]⟩
  let alt := {start with external := bus}
  have other := SlotModel.HighCert.Input.alternate cpu bus (fr.mono fun _ hp => hp.low)
  have ip : start.RIP = pc := (raised_fields (sig k) a).2.2.2.2.2.1.trans s.ip
  have enc : Encoded start.RIP op.bytes := by rw [ip]; exact s.site.bytes
  obtain ⟨allowed,t,step,book,raw⟩ :=
    s.site.checked (raiseSignal (sig k) a).tsc rfl start cpu ha.vmx enc guard
  obtain ⟨_,u,step',book',raw'⟩ :=
    s.site.checked (raiseSignal (sig k) a).tsc rfl alt other ha.vmx enc otherGuard
  have eff : ∀ smp, op.eval (project alt) smp = op.eval (project start) smp := eq
  rw [eff] at raw'
  have rel := SlotModel.SysTransition.realizes_agree (other := bus)
    raw raw' (book.trans book'.symm) allowed same rfl
  have loc : RunSecurity.LocalService w e (raiseSignal (sig k) a) t.external.ram := by
    rw [← atK]
    exact DmaRun.locality_at hb sig k _
  obtain ⟨obs,agree⟩ := RunSecurity.complete_local (RunSecurity.replacement same) rel
    (fun _ hp nic => RunSecurity.nic_outside_slot hb.1 nic 0 hp) loc
  have first : BusStep e (raiseSignal (sig k) a) t := step
  have second : BusStep e (replaceRam (raiseSignal (sig k) a) m) u := step'
  refine ⟨?_,_,_,first.ram,second.ram,rel.ram⟩
  rw [first.retire,second.retire]
  exact ⟨obs,agree⟩

theorem sampledGuard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (s : SlotModel.NetRun.Sampled w e sig pc op k a c o) (low : LowRead op) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) ∧
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (raiseSignal (sig k) a)) := by
  refine ⟨⟨?_,?_,fun _ _ eq => sampledReplay hb atK s low eq⟩,?_⟩
  · rw [s.stores]
    intro _ _ mem
    contradiction
  · intro d r step
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (step.symm.trans s.edge)
    rw [(raised_fields (sig k) a).2.2.2.2.1]
    exact fun q hp => s.frame q (SlotModel.NanoTime.slot_outside (w := w) hb.1 0 q hp).1
  · rw [s.stores]
    intro _ _ mem
    contradiction

end Kernel.Proofs.Direct.NetRun.DenialVisit
