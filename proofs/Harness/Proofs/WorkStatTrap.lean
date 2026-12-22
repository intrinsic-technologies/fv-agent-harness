import Harness.Proofs.WorkStatArgs
import Harness.Proofs.ProcessToolsWrap
import Harness.Proofs.WorkStatGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.WorkStat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer (Word)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsElf ProcessResults
open _root_.JobChannel.Harness (Frame)
open _root_.JobChannel.Harness.Tools (Action)
open Harness.Spec.Headline

variable {s t : CPU} {f : Frame} {a : Action}

theorem firstSize (h : Entry s f a) : (ToolsArgs.outputs a).first.length ≤ 256 := by
  have decoded := (ToolsArgs.toolArgs_model_matches_prepare f).trans h.prepared
  obtain ⟨_,eq,bound,_⟩ := (ToolsArgs.toolArgs_model_work_confined decoded).1.layout
  rw [eq,List.length_append]
  simp only [List.length_cons,List.length_nil]
  omega

theorem buffer (h : Entry s f a) :
    (stackPtr s + 0x40).toNat = (stackPtr s).toNat + 64 := by
  have high := h.space.2
  have c : (0x40 : Word).toNat = 64 := rfl
  rw [BitVec.toNat_add_of_lt (by omega),c]

private theorem guarded {c : Region} (path : ToolsTrace.LocalPath c s t)
    (later : ToolIO.toolArgsReturnPC.toNat < (pcAt c.base).toNat ∧
      ToolIO.dispatchPC.toNat < (pcAt c.base).toNat) :
    ProcessTools.Path ProcessTools.OffGate s t := by
  induction path with
  | nil => exact .nil _
  | @cons s t u member step _ ih =>
    have low := member.1
    have off : ProcessTools.OffGate s := by
      constructor
      · intro bad
        rw [bad] at low
        exact Nat.not_lt_of_ge low later.1
      · intro bad
        rw [bad] at low
        exact Nat.not_lt_of_ge low later.2
    exact .cons off step ih

theorem trap (ent : Entry s f a) (tool : a.tool = .stat) : ∃ t, Trap s t := by
  have site : Binary.Site statEntryCode s 0x1b4c :=
    ⟨ent.ready,by rw [ent.ip,tool] <;> rfl,by decide,ent.buf.image.code statEntryFound⟩
  obtain ⟨b,pre,nr,path,dst,sp,bp⟩ := arguments site
  have lo := ent.low
  have hi := ent.space.2
  have mem : Loaded b.external := by rw [pre.mem]; exact ent.buf.image
  have room : ToolsShared.Room b := by unfold ToolsShared.Room; rw [sp]; omega
  have p := room.push
  rw [sp] at p
  obtain ⟨c,call⟩ := push pre.toSite (mem.write (.inr (by omega)))
  have diff : Changed b.external c.external (SpanAt (pushAddr b) 8) := by
    rw [call.mem]; exact change _ _ _ (by omega)
  have mc := diff.live mem
  have rc : ToolsShared.Room c := by unfold ToolsShared.Room; rw [call.sp]; omega
  have top : stackTop c = pcAt 0x1b61 := by
    change memLoad c.external (stackPtr c) 64 = _
    rw [call.sp,call.slot]
  have layout := libLayout rc mc (by rw [top]; decide) wrapperFound
  obtain ⟨t,run,r0,r7,r6⟩ := ProcessTools.Wrapper.enter ⟨call.ready,call.rip,
    by decide,mc.code wrapperFound⟩ layout
  have n := r0.trans ((call.keep 7 (by decide)).trans nr)
  have arg := r7.trans ((call.keep 6 (by decide)).trans path)
  have ptr : gpr t 6 = stackPtr s + 0x40 := by
    rw [r6,call.keep 2 (by decide),dst,ent.bp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have q := rc.push
  rw [call.sp] at q
  have stack : Changed s.external t.external (Spills s 2) := by
    rw [← pre.mem,run.mem]
    exact (diff.widen (by unfold SpanAt Spills; intros; omega)).trans
      ((spill rc).widen (by unfold SpanAt Spills; intros; omega))
  have req : ProcessResults.Request t 0x225d := by
    refine ⟨run.ready,stack.live ent.buf.image,run.rip,by decide,by rw [n]; decide,?_,?_⟩
    · rw [n,arg]; decide
    · intro i hit
      rw [destinations,n,ptr] at hit
      change SpanAt (stackPtr s + 0x40) 32 i at hit
      have := buffer ent
      unfold SpanAt at hit
      right
      omega
  have flow := (ProcessResults.Route.ofLocal pre.route).join (.cons call.trace (.ofLocal run.path))
  have off : ProcessTools.OffGate b := by
    unfold ProcessTools.OffGate
    rw [pre.rip]
    decide
  have away := (guarded pre.route (by decide)).join
    (.cons off call.trace (guarded run.path (by decide)))
  refine ⟨t,flow,away,req,n,arg,ptr,stack,?_,?_,?_⟩
  · rw [run.sp,pushAddr,call.sp,pushAddr,sp]
  · obtain ⟨_,saved,_,_⟩ := layout.slot t run.mem
    rw [run.sp,saved,call.keep 5 (by decide),bp]
  · obtain ⟨_,_,_,ret⟩ := layout.slot t run.mem
    rw [run.sp,pushAddr,BitVec.sub_add_cancel,ret,top]

theorem Trap.dest (h : Trap s t) :
    destinations t = SpanAt (stackPtr s + 0x40) 32 := by
  funext i
  rw [destinations,h.nr,h.dst]
  rfl

end JobChannel.HTTPS.Agent.WorkStat
