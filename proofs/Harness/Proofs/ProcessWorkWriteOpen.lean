import Harness.Proofs.ProcessWorkWriteGuard
import Harness.Proofs.ProcessWorkWriteSites
import Harness.Proofs.ProcessResultsWriteFileSpec
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessWorkWrite

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs
open ToolsEffects (body18a0 body18a0Found)
open _root_.JobChannel.Harness
open ProcessResults (Entry SavedSlots StackRoom Request)

variable {s t u : CPU} {f : Frame} {a : Tools.Action} {c : Region}

def Scratch (s : CPU) (j : Nat) := 0x103ef0000 ≤ j ∧ j < (stackPtr s).toNat

structure Kept (s t : CPU) : Prop where
  sp : stackPtr t = stackPtr s
  memory : Changed s.external t.external (Scratch s)

theorem Kept.trans (h : Kept s t) (k : Kept t u) : Kept s u :=
  ⟨k.sp.trans h.sp,h.memory.trans (k.memory.widen (by unfold Scratch; rw [h.sp]; exact fun _ => id))⟩

theorem Kept.same (mem : t.external = s.external) (sp : stackPtr t = stackPtr s) :
    Kept s t := ⟨sp,by rw [mem]; exact .refl⟩

theorem Kept.slots (h : Kept s t) (room : StackRoom s) : SavedSlots s t := by
  refine ProcessResults.SavedSlots.ofChange room h.sp h.memory ?_
  unfold Scratch
  intros
  omega

theorem valueSafe (entry : Entry s f a) :
    0 ∉ a.value ∧ a.value.length ≤ 65536 := by
  obtain ⟨shape,clean,_,bound⟩ := toolArgs_value_safe
    ((toolArgs_model_matches_prepare f).trans entry.prepared)
  rw [shape,List.length_append] at bound
  change a.value.length + 1 ≤ 65536 + 1 at bound
  exact ⟨clean,by omega⟩

theorem Kept.path (h : Kept s t) (entry : Entry s f a) :
    Resident t.external 0x10002c0d0 (a.first.bytes ++ [0]) := by
  have size := (Tools.prepare_safe entry.prepared).first.2.1
  have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  refine h.memory.bytes
    (show Resident s.external 0x10002c0d0 (a.first.bytes ++ [0]) from entry.first)
    (by simp only [List.length_append,List.length_singleton]; omega) ?_
  unfold Scratch
  simp only [List.length_append,List.length_singleton]
  intros
  omega

theorem Kept.returned {pc : Nat} (h : Kept s t) (entry : Entry s f a)
    (site : Binary.Site body18a0 t pc) : ProcessResults.WriteFile.Returned t a pc := by
  exact ⟨site,entry.buf.move h.memory (fun _ he => Nat.le_trans (by decide) he.1),
    by rw [h.sp]; exact entry.low,by unfold StackRoom; rw [h.sp]; exact entry.space,h.path entry⟩

theorem lengthPath (entry : Entry s f a) (tool : a.tool = .writeFile) :
    ∃ t, CleanPath s t ∧ Binary.Site body18a0 t 0x1910 ∧ Kept s t ∧
      gpr t 0 = BitVec.ofNat 64 a.value.length := by
  have mem := entry.buf.image
  have low := entry.low
  have high := entry.space.2
  have site : Binary.Site body18a0 s 0x1904 :=
    ⟨entry.ready,by rw [entry.ip,tool]; rfl,wide,mem.code body18a0Found⟩
  obtain ⟨b,path,ptr,sp⟩ := lengthArg site
  have pos : (pushAddr b).toNat = (stackPtr s).toNat - 8 := by
    have eight : (8 : Word).toNat = 8 := rfl
    rw [pushAddr,sp,sub_nat (by omega),eight]
  have mb : Loaded b.external := by rw [path.mem]; exact mem
  obtain ⟨v,push⟩ := call190b path.toSite (mb.write (.inr (by omega)))
  have room : ToolsShared.Room v := by
    unfold ToolsShared.Room
    rw [push.sp]
    omega
  have saved : Changed s.external v.external (Scratch s) := by
    rw [push.mem,path.mem]
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt Scratch; intros; omega)
  have both : Changed s.external (libSpill v) (Scratch s) := by
    have spillPos := room.push
    rw [push.sp] at spillPos
    exact saved.trans ((spill room).widen (by unfold SpanAt Scratch; intros; omega))
  have top : stackTop v = pcAt 0x1910 := by
    change memLoad v.external (stackPtr v) 64 = _
    rw [push.sp,push.slot]
  have vm := saved.live mem
  have layout := libLayout room vm (by rw [top]; decide) strlenFound
  have start : Binary.Site strlenCode v 0xf70 :=
    ⟨push.ready,push.rip,wide,vm.code strlenFound⟩
  obtain ⟨t,ret⟩ := strlen_ret_traced (xs := a.value) start layout (by
    intro w eq
    have bytes : Resident w.external 0x100030210 (a.value ++ [0]) := by
      have size := (valueSafe entry).2
      have base : (0x100030210 : Word).toNat = 0x100030210 := rfl
      rw [eq]
      refine both.bytes (show Resident s.external 0x100030210 (a.value ++ [0]) from entry.value)
        (by simp only [List.length_append,List.length_singleton]; omega) ?_
      unfold Scratch
      simp only [List.length_append,List.length_singleton]
      intros
      omega
    have mw : Loaded w.external := by rw [eq]; exact both.live mem
    rw [push.keep 7 (by decide),ptr]
    have size := (valueSafe entry).2
    have base : (0x100030210 : Word).toNat = 0x100030210 := rfl
    exact ⟨mw.bytes bytes (.inl (by simp only [List.length_append,List.length_singleton]; omega)),
      (valueSafe entry).1⟩)
  have ip := ret.rip.trans top
  have mt : Loaded t.external := by rw [ret.mem]; exact both.live mem
  have run := ProcessTools.Path.early (ParserRoute.ofFlow
    (ret.path.resume (by rw [ip]; exact push.resume)))
  have off : ProcessTools.OffGate b := by unfold ProcessTools.OffGate; rw [path.rip]; decide
  refine ⟨t,(ProcessTools.Path.late path.route).join (.cons off push.trace run),
    ⟨ret.ready,ip,wide,mt.code body18a0Found⟩,⟨?_,?_⟩,ret.value⟩
  · rw [ret.sp,push.sp,pushAddr,BitVec.sub_add_cancel,sp]
  · rw [ret.mem]; exact both

structure Opening (s t : CPU) (a : Tools.Action) : Prop extends Kept s t where
  request : Request t 0x1929
  nr : gpr t 0 = 4
  name : gpr t 7 = 0x10002c0d0
  flags : gpr t 6 = 0x241
  mode : gpr t 2 = 420
  size : gpr t 8 = BitVec.ofNat 64 a.value.length

theorem openPath (entry : Entry s f a) (tool : a.tool = .writeFile) :
    ∃ t, CleanPath s t ∧ Opening s t a := by
  obtain ⟨b,route,site,kept,len⟩ := lengthPath entry tool
  obtain ⟨t,path,nr,name,flags,mode,saved,sp⟩ := openArgs site
  have both := kept.trans (Kept.same path.mem sp)
  refine ⟨t,route.join (.late path.route),both,⟨path.ready,both.memory.live entry.buf.image,
    path.rip,by decide,by rw [nr]; decide,?_,?_⟩,nr,name,flags,mode,saved.trans len⟩
  · intro bad
    rw [nr] at bad
    exact False.elim ((by decide : ¬ ((4 : Word) = 0 ∨ (4 : Word) = 1)) bad)
  · intro i hit
    rw [ProcessResults.destinations,nr] at hit
    exact False.elim hit

end JobChannel.HTTPS.Agent.ProcessWorkWrite
