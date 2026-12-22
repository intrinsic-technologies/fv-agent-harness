import Kernel.Proofs.FlowCertTransportEarlySend
import Kernel.Proofs.FlowCertTransportEarlyPoll
import Kernel.Proofs.ColdGuardPagingNicExchangePC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open NicAdmin NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_value

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {s : Addr}

theorem probe_capsKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = {}) (ip : b.cpu.RIP = 0x208cce)
    (base : b.cpu.GPR[14] = 0xa8000040) (sp : b.cpu.GPR[4] = 0x123fe90)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Caps w e sig i b j c) := by
  refine (send_capsKept (sig := sig) (i := i) he h idle ip base ptr).plan.bind ?_
  rintro k a ⟨start,sent⟩
  have stack := (sent.regs 4 (by decide) (by decide)).trans sp
  refine (await_capsKept (sig := sig) (i := k) he sent.ready sent.active sent.pc sent.id stack
    (by rw [sent.frequency]; exact nz)).bind ?_
  rintro j c ⟨clock,out⟩
  have pre := Exchange.awaited (rs := [0,1,2,3,6,12,15]) sent out
    (by simp; decide) (by simp [changed,capLayout]; decide)
  rcases out.route with ⟨hit,done⟩|⟨stop,_⟩
  · refine (caps_readKept (sig := sig) (i := j) he out.ready out.active hit done rfl).plan.bind ?_
    rintro l d ⟨loadStep,rd,val⟩
    refine (compareKept (sig := sig) (i := l) he rd.ready rd.active
      (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Probe.caps_value (x := view d) rd.pc val).direction).plan.weaken ?_
    rintro u f ⟨branch,cmp⟩
    exact ⟨((start.trans clock).trans loadStep).trans branch,
      (pre.read rd (by simp)).branch cmp,.inl ⟨cmp.pc,cmp.keep rd.done⟩⟩
  · exact .here ⟨start.trans clock,pre,.inr stop⟩

theorem probe_statusKept (r : ResetPhase) (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (idle : b.nic.dev = r.device)
    (ip : b.cpu.RIP = 0x209c60) (sp : (view b).regs[4] = s+24)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ Status w e sig r s i b j c) := by
  refine (send_statusKept (sig := sig) (i := i) r he h idle ip ptr).plan.bind ?_
  rintro k a ⟨start,sent⟩
  have stack := (sent.regs 4 (by decide) (by decide)).trans sp
  refine (await_statusKept (sig := sig) (i := k) he lo hi sent.ready sent.active sent.pc sent.id stack
    (by rw [sent.frequency]; exact nz)).bind ?_
  rintro j c ⟨clock,out⟩
  have pre := Exchange.awaited (rs := [0,1,2,3,6,13,14]) sent out
    (by simp; decide) (by simp [changed,stsLayout]; decide)
  rcases out.route with ⟨hit,done⟩|⟨stop,dead⟩
  · refine (status_readKept (sig := sig) (i := j) he out.ready out.active hit done rfl).plan.weaken ?_
    rintro l d ⟨loadStep,rd,val⟩
    exact ⟨(start.trans clock).trans loadStep,pre.read rd (by simp),rd.pc,.inl ⟨val,rd.done⟩⟩
  · exact .here ⟨start.trans clock,pre,stop,.inr (dead rfl)⟩

end Kernel.Proofs.Direct.NetRun.Early
