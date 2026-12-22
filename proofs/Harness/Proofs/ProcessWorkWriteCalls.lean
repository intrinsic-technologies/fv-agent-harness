import Harness.Proofs.ProcessWorkWriteOpen
import Harness.Proofs.ProcessWorkWriteReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessWorkWrite
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body18a0 body18a0Found)
open ToolsElf (fullCode fullFound)
open _root_.JobChannel.Harness Harness.Spec.Headline
open ProcessResults (Entry Request Resume)

variable {s t u b v : CPU} {f : Frame} {a : Tools.Action}
  {r : KernelRun} {k n pc : Nat} {e : ResultIO.Event}

theorem unchanged (post : Resume r k n e t u pc)
    (nr : gpr t 0 = 1 ∨ gpr t 0 = 4 ∨ gpr t 0 = 5) :
    Changed t.external u.external (fun _ => False) := by
  refine post.frame.widen ?_
  intro i d
  rcases nr with h|h|h <;> rw [ProcessResults.destinations,h] at d <;> exact d

theorem Kept.resume (h : Kept s t) (post : Resume r k n e t u pc)
    (nr : gpr t 0 = 1 ∨ gpr t 0 = 4 ∨ gpr t 0 = 5) : Kept s u :=
  ⟨(post.kept 4 (by decide) (by decide) (by decide) (by decide)).trans h.sp,
    h.memory.trans ((unchanged post nr).widen (fun _ => False.elim))⟩

theorem Opening.after (h : Opening s t a) (post : Resume r k n e t u 0x1929) :
    Kept s u ∧ Binary.Site body18a0 u 0x192b ∧ gpr u 8 = BitVec.ofNat 64 a.value.length := by
  have m := (unchanged post (.inr (.inl h.nr))).live h.request.image
  exact ⟨h.toKept.resume post (.inr (.inl h.nr)),
    ⟨post.ready,post.ip,wide,m.code body18a0Found⟩,
    (post.kept 8 (by decide) (by decide) (by decide) (by decide)).trans h.size⟩

structure Called (s b : CPU) (a : Tools.Action) : Prop where
  site : Binary.Site fullCode b 0x1030
  image : Loaded b.external
  room : ToolsShared.Room b
  stack : stackPtr b + 8 = stackPtr s
  top : stackTop b = pcAt 0x1949
  memory : Changed s.external b.external (Scratch s)
  desc : gpr b 7 = 2
  data : gpr b 6 = 0x100030210
  len : gpr b 2 = BitVec.ofNat 64 a.value.length
  saved : gpr b 3 = 2

theorem callFull (entry : Entry s f a) (kept : Kept s t)
    (site : Binary.Site body18a0 t 0x192b) (fd : gpr t 0 = 2)
    (size : gpr t 8 = BitVec.ofNat 64 a.value.length) :
    ∃ b, CleanPath t b ∧ Called s b a := by
  obtain ⟨u,p,desc,data,len,saved,sp⟩ := writeArgs site fd
  have stable := kept.trans (Kept.same p.mem sp)
  have image := stable.memory.live entry.buf.image
  have lo := entry.low
  have hi := entry.space.2
  have atSP : (pushAddr u).toNat = (stackPtr s).toNat - 8 := by
    have eight : (8 : Word).toNat = 8 := rfl
    rw [pushAddr,stable.sp,sub_nat (by omega),eight]
  obtain ⟨b,push⟩ := call1944 p.toSite (image.write (.inr (by omega)))
  have change8 : Changed u.external b.external (Scratch s) := by
    rw [push.mem]
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt Scratch; intros; omega)
  have live := change8.live image
  have off : ProcessTools.OffGate u := by unfold ProcessTools.OffGate; rw [p.rip]; decide
  refine ⟨b,(ProcessTools.Path.late p.route).join (.cons off push.trace (.nil _)),⟨push.ready,push.rip,wide,
    live.code fullFound⟩,live,?_,?_,?_,stable.memory.trans change8,
    (push.keep 7 (by decide)).trans desc,(push.keep 6 (by decide)).trans data,
    (push.keep 2 (by decide)).trans (len.trans size),(push.keep 3 (by decide)).trans saved⟩
  · unfold ToolsShared.Room
    rw [push.sp]
    omega
  · rw [push.sp,pushAddr,BitVec.sub_add_cancel,stable.sp]
  · change memLoad b.external (stackPtr b) 64 = _
    rw [push.sp,push.slot]

theorem Called.changes (h : Called s b a) (diff : Changed b.external t.external (Spills b 5)) :
    Changed s.external t.external (Scratch s) := by
  have lo := h.room.1
  have hi := h.room.2
  have eight : (8 : Word).toNat = 8 := rfl
  have pos : (stackPtr s).toNat = (stackPtr b).toNat+8 := by
    rw [← h.stack,BitVec.toNat_add_of_lt (by omega),eight]
  exact h.memory.trans (diff.widen (by unfold Spills Scratch; intros; omega))

structure Closing (s t : CPU) (value : Int) : Prop extends Kept s t where
  request : Request t 0x1954
  nr : gpr t 0 = 5
  fd : gpr t 7 = 2
  stored : (gpr t 14).toInt = value

theorem Called.close {value : Word} (h : Called s b a) (ret : Full.Back b v u value) :
    ∃ t, CleanPath v t ∧ Closing s t value.toInt := by
  have ip := ret.rip.trans h.top
  have image := ret.memory.live h.image
  obtain ⟨t,p,nr,fd,saved,sp⟩ := closeArgs ⟨ret.ready,ip,wide,image.code body18a0Found⟩
    (ret.fd.trans h.saved)
  have mem : Loaded t.external := by rw [p.mem]; exact image
  have kept : Kept s t := ⟨sp.trans (ret.sp.trans h.stack),by rw [p.mem]; exact h.changes ret.memory⟩
  refine ⟨t,(ProcessTools.Path.early (.ofLocal ret.path)).join (.late p.route),kept,
    ⟨p.ready,mem,p.rip,by decide,by rw [nr]; decide,?_,?_⟩,nr,fd,by rw [saved,ret.result]⟩
  · exact fun _ => fd
  · intro i d
    rw [ProcessResults.destinations,nr] at d
    exact False.elim d

theorem Called.empty (h : Called s b a) (empty : a.value = []) :
    ∃ t, CleanPath b t ∧ Closing s t 0 := by
  obtain ⟨u,ret⟩ := Full.empty h.site h.image h.room (by rw [h.len,empty]; rfl)
    (by rw [h.top]; decide) (by rw [h.top]; kernel_rfl)
  exact h.close ret

theorem Called.finish (h : Called s b a) (site : Binary.Site fullCode v 0x1115)
    (frame : Full.Frame b v) : ∃ t, CleanPath v t ∧ Closing s t (gpr v 8).toInt := by
  obtain ⟨u,ret⟩ := Full.finish site frame h.image (by rw [h.top]; decide) (by rw [h.top]; kernel_rfl)
  exact h.close ret

theorem Closing.after {value : Int} (h : Closing s t value)
    (post : Resume r k n e t u 0x1954) :
    Kept s u ∧ Binary.Site body18a0 u 0x1956 ∧ (gpr u 14).toInt = value := by
  have image := (unchanged post (.inr (.inr h.nr))).live h.request.image
  exact ⟨h.toKept.resume post (.inr (.inr h.nr)),⟨post.ready,post.ip,wide,image.code body18a0Found⟩,
    by rw [post.kept 14 (by decide) (by decide) (by decide) (by decide),h.stored]⟩

end JobChannel.HTTPS.Agent.ProcessWorkWrite
