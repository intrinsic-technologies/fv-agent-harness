import X86Proofs.Instructions.Not.Generated.R.Triple
import Harness.Proofs.ProcessResultsOverflowCommon
import Harness.Proofs.ProcessResultsOverflowClip
import Harness.Proofs.ProcessResultsOverflowStr

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word)
open ToolsElf (strCode strFound putCode putFound)
variable {s a t : CPU} {src : Word} {xs bs : Bytes}

private theorem retStr : ReturnAt strCode 0x1206 := by
  intro s p read target
  exact ⟨by rw [Member,p.rip]; decide,ToolsTrace.ret p read target rfl rfl⟩

private theorem scanned (p : Binary.Site strCode s 0x1190) (h : Accum s xs) (stk : stack s)
    (area : 0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000)
    (sep : 0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200)
    (input : ToolsArgs.CStringAt s src bs) (ptr : gpr s 7 = 0x10000c000) (read : gpr s 6 = src) :
    ∃ t, Stored strCode 0x1206 s t (xs ++ bs) := by
  obtain ⟨a,scan,keep,num⟩ := scanString p (xs := bs) (by rw [read]; exact input)
  have sp : stackPtr a = stackPtr s := keep 4 (by decide)
  have slot : stack a := by unfold stack pushAddr; rw [sp]; exact stk
  have bytes : Resident a.external src bs := by rw [scan.mem]; exact input.src.data.head
  obtain ⟨t,out⟩ := storeStr scan.toSite (h.same scan.mem) slot ((keep 7 (by decide)).trans ptr)
    (by omega) sep bytes ((keep 6 (by decide)).trans read) num
  refine ⟨t,out.prepend scan ?_⟩
  intro i ne
  apply keep
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne ⊢
  exact ne.2.1

theorem appendStringLocal :
  ∀ {s a : CPU} {src : Word} {xs bs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    (0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000) →
    (0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200) →
    ToolsArgs.CStringAt s src bs → gpr s 7 = 0x10000c000 → gpr s 6 = src →
    ToolsTrace.Pushed s a 0x1190 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ bs) ∧
      ToolsTrace.LocalPath strCode a t := by
  intro s a src xs bs ret h room area sep input ptr read call low
  obtain ⟨stk,spill⟩ := pushed room call
  have sp := room.push
  unfold ToolsShared.Room at room
  have buf : Accum a xs := move h spill (by unfold SpanAt; intros; omega)
  have data := spill.bytes input.src.data (by rw [List.length_append,List.length_singleton]; omega)
    (by unfold SpanAt; rw [List.length_append,List.length_singleton]; intros; omega)
  have str : ToolsArgs.CStringAt a src bs :=
    ⟨buf.descriptor.image.bytes data (.inl (by rw [List.length_append,List.length_singleton]; omega)),
      input.clean⟩
  obtain ⟨u,out⟩ := scanned ⟨call.ready,call.rip,wide,buf.descriptor.image.code strFound⟩
    buf stk area sep str ((call.keep 7 (by decide)).trans ptr) ((call.keep 6 (by decide)).trans read)
  exact out.finish retStr room call low

theorem tailStringLocal :
  ∀ {s : CPU} {src : Word} {xs bs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    (0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000) →
    (0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200) →
    ToolsArgs.CStringAt s src bs → gpr s 7 = 0x10000c000 → gpr s 6 = src →
    ReadyToStep s → s.RIP = pcAt 0x1190 → stackTop s = pcAt ret →
    ToolsTrace.needed (pcAt ret) = 0 → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, TailReturn s t ret (xs ++ bs) ∧
      ToolsTrace.LocalPath strCode s t := by
  intro s src xs bs ret h room area sep input ptr read ready ip slot resume low
  have sp := room.push
  unfold ToolsShared.Room at room
  have stk : stack s := by unfold stack; omega
  obtain ⟨u,out⟩ := scanned ⟨ready,ip,wide,h.descriptor.image.code strFound⟩
    h stk area sep input ptr read
  obtain ⟨t,path,done,rip,buf,frame,rsp,keep⟩ := out.retire retStr (by omega) slot resume low
  exact ⟨t,⟨.ofLocal path,done,rip,buf,frame.widen
    (by unfold changes putChanges libraryWrites Spills SpanAt; intros; omega),rsp,keep⟩,path⟩

theorem appendString : AppendString := by
  intro s a src xs bs ret h room area sep input ptr read call low
  obtain ⟨t,out,_⟩ := appendStringLocal h room area sep input ptr read call low
  exact ⟨t,out⟩

theorem tailString : TailString := by
  intro s src xs bs ret h room area sep input ptr read ready ip slot resume low
  obtain ⟨t,out,_⟩ := tailStringLocal h room area sep input ptr read ready ip slot resume low
  exact ⟨t,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
