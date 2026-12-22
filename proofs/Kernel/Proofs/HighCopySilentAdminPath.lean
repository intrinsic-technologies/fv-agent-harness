import Kernel.Proofs.HighCopySilentRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress.Silent
silent_check NicBar.groupRegisters
end Kernel.Proofs.Direct.RunIngress.Silent

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (accepted bit)
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

silent_override NicBar.PayloadRoute.planString := by
  obtain ⟨test,stop,d,tail⟩ := route.tail
  have no : pc ≠ KernelLinkMap.pinned.execCloexecPc := by
    rcases route.which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have read := RunIngress.Silent.Checked.NicAdmin.LoadSite.planPC (sig := sig) (i := i) route.issue
    he ready.toReady ready.dmaBacked pre.ip
    (RunIngress.Silent.Checked.NicBar.payloadGuardAt pre.base pre.index) no
  apply (RunIngress.Silent.projectCost w (Q := PC.protect (NicAdmin.ReadCheck w e sig)) read
    (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inl chk.1)),chk.2⟩)).bind (m := 8)
  intro l z load
  obtain ⟨k,a,o,rfl,path,mt,_,wit⟩ := load.last
  obtain ⟨next,bp,si⟩ := (pre.pauses path mt).1.after wit
  have run := acceptPayloadString (sig := sig) (i := k+1) tail he
    (NicAdmin.ready_load ready load) next bp si
  have sample := StringStep.load load (fun _ _ => rfl)
  exact (RunIngress.Silent.projectCost w (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (RunIngress.Silent.PlanCost.ofSafe (w := w) run)
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).weaken
      (fun out => ⟨sample.trans out.1,pre.pass route load out.2⟩)

end Kernel.Proofs.Direct.NicBar

namespace Kernel.Proofs.Direct.NicBar.Empty
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

silent_override NicBar.Empty.samplePlan := by
  have cert := indexGuard (v := view x) pre.pc
  apply (RunIngress.Silent.history w (RunIngress.Silent.Checked.NicBar.groupRegisters (i := i)
    (sig := sig) he ready cert.direction (fun _ post => post.2.2))).bind (m := 1)
  rintro k a ⟨_,lo,part,v,⟨pc,regs,_⟩,mt⟩
  obtain ⟨base,index⟩ := pre.addresses (a := a) (mt.regs.trans regs)
  have load := RunIngress.Silent.Checked.NicAdmin.LoadSite.planPC (i := k) (sig := sig)
    NicAdmin.ip2093f0 he part.ready.toReady part.ready.dmaBacked (mt.pc.trans pc)
    (RunIngress.Silent.Checked.NicBar.Empty.loadGuard base index) (by decide)
  exact (RunIngress.Silent.projectCost w (Q := PC.protect (NicAdmin.ReadCheck w e sig)) load
    (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inl chk.1)),chk.2⟩)).weaken
      (fun read => pre.sample ready lo part (mt.regs.trans regs) read)

end Kernel.Proofs.Direct.NicBar.Empty

namespace Kernel.Proofs.Direct.RunIngress.Silent
silent_check RunGuardCold.adminPath
silent_check RunGuardCold.ResetAt.armedTick

end Kernel.Proofs.Direct.RunIngress.Silent
