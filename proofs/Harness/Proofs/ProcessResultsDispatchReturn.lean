import Harness.Proofs.ProcessResultsDispatchGuard
import Harness.Proofs.ProcessResultsDeniedPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (dispatchCode dispatchFound)
open ToolsEffects (body2000 body2000Found)
open ProcessTools (OffGate)
open Harness.Spec.Headline
open _root_.JobChannel.Harness (literal)

def RejectReturn : Prop :=
  ∀ {s : CPU}, Binary.Site dispatchCode s 0x19ae → Loaded s.external →
    ∃ t, ProcessTools.Path OffGate s t ∧ Binary.Site body2000 t 0x2085 ∧
      t.external = s.external ∧ gpr t = setReg (gpr s) 15 0

def RejectFormat : Prop :=
  ∀ {s : CPU} {src : Word} {bs : Bytes}, Binary.Site dispatchCode s 0x19a9 →
    PartialReply s [] → ToolsShared.Room s → gpr s 7 = 0x10000c000 → gpr s 6 = src →
    Message src bs → bs.length ≤ 16384 →
    ∃ t, ProcessTools.Path OffGate s t ∧ Denied s t bs

def RejectMessage : Prop :=
  ∀ {s : CPU}, Binary.Site dispatchCode s 0x199b → PartialReply s [] → ToolsShared.Room s →
    ∃ t, ProcessTools.Path OffGate s t ∧ Denied s t (literal "tools: invalid arguments or path denied")

theorem rejectToolTraced : RejectToolTraced := by
  intro s site
  obtain ⟨t,route,regs,a,first,ip,second⟩ := deniedPath site
  have before : OffGate s := by unfold OffGate; rw [site.rip]; decide
  have middle : OffGate a := by unfold OffGate; rw [ip]; decide
  exact ⟨t,route,regs,.cons before first (.cons middle second (.nil _))⟩

variable {s t : CPU} {c : Region}

private theorem offRegion (path : ToolsTrace.LocalPath c s t)
    (ret : ¬ ((pcAt c.base).toNat ≤ ToolIO.toolArgsReturnPC.toNat ∧
      ToolIO.toolArgsReturnPC.toNat < (pcAt c.base).toNat + c.bytes.length))
    (gate : ¬ ((pcAt c.base).toNat ≤ ToolIO.dispatchPC.toNat ∧
      ToolIO.dispatchPC.toNat < (pcAt c.base).toNat + c.bytes.length)) :
    ProcessTools.Path OffGate s t := by
  induction path with
  | nil => exact .nil _
  | cons mem step _ ih =>
    refine .cons ⟨?_,?_⟩ step ih
    · intro eq
      rw [Member,eq] at mem
      exact ret mem
    · intro eq
      rw [Member,eq] at mem
      exact gate mem

private theorem routeOfPath (path : ProcessTools.Path OffGate s t) : Route s t := by
  induction path with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

theorem rejectReturn : RejectReturn := by
  intro s p image
  obtain ⟨u,atStatus,step,e⟩ := execStep p.tracked 0x2082
    (jmp_rel32_effect_step_data 0x1000019ae 0x6cf (Nat.lt_of_lt_of_le (by decide) p.wide))
    (jmp_rel32_effect_exact_data 0x1000019ae 0x6cf (Nat.lt_of_lt_of_le (by decide) p.wide))
    p.rip rfl rfl rfl rfl
  have regs : gpr u = gpr s :=
    funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have live : Loaded u.external := by rw [atStatus.mem]; exact image
  obtain ⟨t,pt,et⟩ := failureStatus ⟨atStatus.ready,atStatus.rip,wide,live.code body2000Found⟩
  have off : OffGate s := by unfold OffGate; rw [p.rip]; decide
  exact ⟨t,.cons off step (offRegion pt.route (by decide) (by decide)),pt.toSite,
    pt.mem.trans atStatus.mem,by rw [et,regs]⟩

theorem rejectFormat : RejectFormat := by
  intro s src bs p buf room dst read msg fits
  obtain ⟨a,call⟩ := call19a9 p (buf.image.write (.inr (by
    have low := room.push
    unfold ToolsShared.Room at room
    omega)))
  obtain ⟨b,out⟩ := msg.invoke buf room dst read (by decide)
    (by simpa using fits) call (by decide)
  have site : Binary.Site dispatchCode b 0x19ae :=
    ⟨out.ready,out.rip,wide,out.buf.image.code dispatchFound⟩
  obtain ⟨t,tail,done,mem,regs⟩ := rejectReturn site out.buf.image
  have off : OffGate s := by unfold OffGate; rw [p.rip]; decide
  have path : ProcessTools.Path OffGate s t :=
    .cons off call.trace ((offRegion out.path (by decide) (by decide)).join tail)
  refine ⟨t,path,routeOfPath path,done,out.buf.same mem,?_,by rw [regs]; rfl,?_,?_⟩
  · rw [mem]; exact out.frame
  · change gpr t 4 = _
    rw [regs]; exact out.keep 4 (by decide)
  · rw [regs]; exact out.keep 5 (by decide)

theorem rejectMessage : RejectMessage := by
  intro s site buf room
  obtain ⟨c,pc,ec,initial⟩ := rejectToolTraced site
  have stack : stackPtr c = stackPtr s := by
    change gpr c 4 = _
    rw [ec]; rfl
  have space : ToolsShared.Room c := by rw [ToolsShared.Room,stack]; exact room
  obtain ⟨t,path,out⟩ := rejectFormat pc.toSite (buf.same pc.mem) space (by rw [ec]; rfl)
    (by rw [ec]; rfl) Message.invalidArgs (by decide)
  refine ⟨t,initial.join path,(Route.ofLocal pc.route).join out.route,out.site,out.buf,?_,out.flag,
    out.sp.trans stack,by rw [out.bp,ec]; rfl⟩
  have kept := out.frame
  unfold putFootprint Spills at kept ⊢
  rw [pc.mem,stack] at kept
  exact kept

end JobChannel.HTTPS.Agent.ProcessResults
