import Kernel.Proofs.EntryRestoreHandoffState
import Kernel.Proofs.LoaderBoundaryHigh
import Kernel.Proofs.RoleLoaderHandoff

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry Rep

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i : Nat} {x y : View} {o r : StepObs}

structure StringReady (b : PlatformState) : Prop where
  es : b.cpu.ES.is_code.isSome ∧ b.cpu.ES.is_64bit_mode_data_segment.isSome
  df : DirectionFlagClear b.cpu.RFLAGS

theorem StringReady.boot (hb : Booted pin w e b) : StringReady b := by
  obtain ⟨_,hd,_⟩ := (entry hb).memory
  refine ⟨?_,?_⟩
  · rw [boot_entry_eq hb hd]
    exact ⟨rfl,rfl⟩
  · rw [(entry hb).flags]
    rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem StringReady.transfer (h : StringReady b) (es : c.cpu.ES = b.cpu.ES)
    (df : dfBit c.cpu.RFLAGS = dfBit b.cpu.RFLAGS) : StringReady c :=
  ⟨es.symm ▸ h.es,df.trans h.df⟩

theorem StringReady.mapped (h : StringReady b) (ready : HighCert.Ready w e b)
    (service : ServiceInput b.cpu.external) (metadata : Metadata.Backed b.cpu.external) : Mapped b :=
  ⟨h.es,h.df,ready.root,ready.tables,service.page_backed,metadata⟩

theorem enterRoles (he : EnvValid c6iMetalLayout e)
    (ready : HighCert.Ready w e b)
    (strings : StringReady b) (call : RoleLoader.Handoff x y)
    (service : ServiceInput y.ram) (metadata : Metadata.Backed y.ram)
    (mt : Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (EntryCheck w e sig)) 516 i b
      (fun j c => Entered w e sig i b j c ∧ ServiceInput c.cpu.external ∧
        c.cpu.GPR[5] = x.regs[5]) := by
  have srv := service.stable ready.cpu.world fr
  have backing := Metadata.frame metadata (fr.mono fun _ hp => Wipe.stable hp ready.cpu.world)
  have actual := strings.mapped ready srv backing
  have regs (k : Fin 32) : b.cpu.GPR[k] = y.regs[k] :=
    congrArg (fun t : X86.Runtime.Array 32 Addr => t[k]) mt.regs
  apply (enter (i := i) (sig := sig) he ready.toReady actual (mt.pc.trans call.pc)
    ((regs 4).trans call.sp) ((regs 7).trans call.arg)).weaken
  exact fun post => ⟨post,post.service srv,post.bp.trans ((regs 5).trans call.bp)⟩

theorem enterJoined (he : EnvValid c6iMetalLayout e)
    (strings : StringReady b)
    (arr : LoaderBoundary.Joined w e a (fun y => RoleLoader.Handoff x y ∧ ServiceInput y.ram ∧
      Wipe.page.backed y.ram ∧ Wipe.boot.backed y.ram) b) :
    Resume.PlanCost e sig (PC.protect (EntryCheck w e sig)) 516 i b
      (fun j c => Entered w e sig i b j c ∧ ServiceInput c.cpu.external ∧
        c.cpu.GPR[5] = x.regs[5]) := by
  obtain ⟨links,_,_,⟨call,srv,_,metadata⟩,mt,fr⟩ := arr
  exact enterRoles he links.toHigh strings call srv metadata mt.direct fr

end Kernel.Proofs.Direct.EntryRestore.Handoff
