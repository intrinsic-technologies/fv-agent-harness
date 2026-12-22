import Harness.Proofs.ProcessToolsFullStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word natWord)
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u y : CPU} {i j k : Nat} {e : Entry} {v : BitVec 32} {fd : Word}

theorem Writing.suffix (h : Writing y u e fd j k) (call : FullCall t y e fd)
    (row : FileCall t i e v) :
    Resident u.external (bump (pcAt e.data) k) (e.file.data.drop k) ∧
      Window.Span pages (bump (pcAt e.data) k).toNat (e.file.data.drop k).length ∧
      (e.file.data.drop k).length = e.size-k := by
  have entry := entry_here row.mem row.words row.entry
  have len := entry.file.2.1
  obtain ⟨_,_,_,lo,bound⟩ := fileRange (List.mem_of_getElem? row.entry)
  have lt := h.remaining
  have d : Changed t.external u.external Below :=
    call.diff.trans (h.diff.widen (by unfold FullArea Below StackBelow; intros; omega))
  have bytes := d.bytes entry.contents (by omega) (by unfold Below StackBelow; intros; omega)
  have split : Resident u.external (pcAt e.data) (e.file.data.take k ++ e.file.data.drop k) := by
    rw [List.take_append_drop]
    exact bytes
  have suffix := split.tail
  rw [List.length_take,len,Nat.min_eq_left (Nat.le_of_lt lt)] at suffix
  refine ⟨suffix,?_,by rw [List.length_drop,len]⟩
  rw [bump_nat _ _ (by omega),List.length_drop,len]
  exact mapImage (by omega) (by omega)

structure Offered (y u : CPU) (e : Entry) (fd : Word) (k : Nat) : Prop
    extends Writing y u e fd 0x1072 k where
  nr : gpr u 0 = 1
  desc : gpr u 7 = fd
  ptr : gpr u 6 = bump (pcAt e.data) k
  size : gpr u 2 = word (e.size-k)

theorem Writing.offer (h : Writing y s e fd 0x1060 k) (entry : e ∈ manifest) :
    ∃ u, Path OffGate s u ∧ Offered y u e fd k := by
  obtain ⟨u,p,nr,desc,data,len,keep⟩ := offerRemaining_kept h.site
  have frame : FullFrame y u :=
    ⟨by rw [p.mem]; exact h.diff,by rw [p.mem]; exact h.stack,
      (keep 4 (by decide)).trans h.sp,(keep 5 (by decide)).trans h.bp,
      (keep 12 (by decide)).trans h.saved12,(keep 13 (by decide)).trans h.saved13⟩
  refine ⟨u,.early (.ofLocal p.route),⟨frame,p.toSite,(keep 9 (by decide)).trans h.total,
    (keep 10 (by decide)).trans h.data,(keep 3 (by decide)).trans h.out,
    (keep 8 (by decide)).trans h.progress,(keep 14 (by decide)).trans h.pollfd,h.remaining⟩,
    nr,desc.trans h.out,?_,?_⟩
  · rw [data,h.data,h.progress,BitVec.shiftLeft_zero]
    exact BitVec.add_zero _
  · have small := (fileRange entry).2.1
    have lt := h.remaining
    rw [len,h.total,h.progress]
    apply BitVec.eq_of_toNat_eq
    rw [sub_nat (by rw [natWord (by omega),natWord (by omega)]; omega),
      natWord (by omega),natWord (by omega),natWord (by omega)]

end JobChannel.HTTPS.Agent.ProcessTools.Installer
