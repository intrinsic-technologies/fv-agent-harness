import Kernel.Proofs.FlowCertTransportEarlyPayloadStore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Tail «masked» bit slot Output accepted)
open NicExec (Guarded)
open EntryRestore.Handoff (quietES)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.guardedSuccessString

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {v : View} {store join test more stop : Addr} {op : UInt8} {δ : BitVec 8}

theorem payloadAcceptKept (sites : Tail store join test more stop op δ)
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e x)
    (ip : x.cpu.RIP = store) (bp : x.cpu.GPR[5] = 0x123ffd0)
    (si : x.cpu.GPR[6] = 0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 8 i x
      (fun j y => StringStep x y ∧ AcceptedPayload w e sig store join more op i x j y) := by
  apply (payloadStoreKept (i := i) (sig := sig) sites he h.toReady ip bp).history.bind (m := 6)
  rintro k a ⟨pre,_,headStep,out⟩
  have clear : a.cpu.GPR[6] = 0 := by simp [out.regs,«masked»,si]
  have cert := Local.Kernel.Proofs.Direct.NicBar.guardedSuccessString (v := view a) sites out.pc clear
  apply (guarded (i := k) (sig := sig) he out.ready cert).history.weaken
  rintro j b ⟨tail,le,tailStep,post,u,⟨pc,regs,ram⟩,mt,stable⟩
  have path := (pre.trans tail).map (Q := Guarded w e sig) (fun _ _ _ _ _ chk => chk.logged.1)
  rw [ram] at stable
  have frame := out.frame.trans (stable.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area x.cpu.external b.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  have ready := NicAdmin.ready_quiet h post (path.map fun _ _ _ _ _ step => step.1) tables
  have hit : Inside Inputs 0x123ffa4 4 := by direct_guard []
  have after := stable.load (n := 32) (hit.mono fun _ => Inputs.stable h.cpu.world)
  refine ⟨headStep.trans tailStep,ready,mt.pc.trans pc,?_,after.trans out.read,frame,path,k,a,le,out⟩
  change u.regs = accepted op a.cpu.GPR at regs
  rw [out.regs] at regs
  exact mt.regs.trans regs

variable {pc : Addr} {up : Bool}

theorem payloadRouteKept (route : PayloadRoute pc more op)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (pre : PayloadInput pc op h up x) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 9 i x
      (fun j y => StringStep x y ∧ PayloadPass w e sig pc more op h up i x j y) := by
  obtain ⟨test,stop,d,tail⟩ := route.tail
  have no : OutsideEntry pc := by
    unfold OutsideEntry
    rcases route.which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have read := loadPlan route.issue (sig := sig) (i := i) he ready.toReady ready.dmaBacked
    pre.ip (payloadGuardAt pre.base pre.index) no
  apply (read.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr (.inr (.inl chk.logged.1))))).bind (m := 8)
  intro l z load
  obtain ⟨k,a,o,rfl,path,mt,_,wit⟩ := load.last
  obtain ⟨next,bp,si⟩ := (pre.pauses path mt).1.after wit
  have run := payloadAcceptKept (sig := sig) (i := k+1) tail he
    (NicAdmin.ready_load ready load) next bp si
  have sample := StringStep.load load (fun _ _ => rfl)
  exact (run.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inl chk.logged.1))).weaken
      (fun out => ⟨sample.trans out.1,pre.pass route load out.2⟩)

end Kernel.Proofs.Direct.NetRun.Early
