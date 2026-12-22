import Harness.Proofs.ProcessToolsPrepare

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word natWord)
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u : CPU} {i j k : Nat} {e : Entry}

def SetupArea (j : Nat) : Prop := StackBelow 0x103feff48 j ∨ 0x10002c0d0 ≤ j ∧ j < 0x10002c1d0

structure RowFrame (t : CPU) (i : Nat) (e : Entry) : Prop where
  mem : Loaded t.external
  words : DataWords t.external
  entry : manifest[i]? = some e
  sp : stackPtr t = 0x103feff30
  bp : gpr t 5 = 0x103feff70
  index : gpr t 3 = word i
  offset : gpr t 14 = word i <<< 5

structure Scanning (t : CPU) (i : Nat) (e : Entry) (j k : Nat) (success : BitVec 32) : Prop
    extends RowFrame t i e where
  site : Binary.Site installer t j
  size : gpr t 13 = word e.path.bytes.length
  ptr : gpr t 6 = 0x10002c0d0
  counter : gpr t 12 = word k
  bytes : Resident t.external 0x10002c0d0 (e.path.bytes ++ [0])
  locals : Locals t.external e success

private theorem beginScan (site : Binary.Site installer s 0x17ed)
    (row : e ∈ manifest) (length : gpr s 13 = word e.path.bytes.length)
    (ptr : gpr s 12 = 0x10002c0d0) :
    ∃ t, ToolsTrace.Cursor installer s t 0x1814 ∧ gpr t 6 = 0x10002c0d0 ∧ gpr t 12 = 6 ∧
      ∀ r ∈ ([3,4,5,13,14] : List Reg), gpr t r = gpr s r := by
  obtain ⟨lo,hi⟩ := pathLength row
  have ge : ¬ (gpr s 13).toNat < (7#64).toNat := by
    rw [length,natWord (by omega)]
    exact Nat.not_lt_of_ge lo
  obtain ⟨a,pa,ga,f⟩ := at17ed site.tracked
  obtain ⟨b,pb,gb⟩ := at17f1 pa
  rw [f,decide_eq_false ge] at pb
  obtain ⟨c,pc,gc⟩ := at17f3 pb
  obtain ⟨d,pd,gd⟩ := at17f6 pc
  obtain ⟨t,pt,gt⟩ := at17fc pd
  refine ⟨t,pt,?_⟩
  rw [gt,gd,gc,gb,ga]
  refine ⟨ptr,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem firstByte (site : Binary.Site installer s 0x1770) (mem : Loaded s.external)
    (words : DataWords s.external) (row : EntryHere s.external i e)
    (sp : stackPtr s = 0x103feff30) (bp : gpr s 5 = 0x103feff70) (index : gpr s 3 = word i) :
    ∃ t, ParserRoute s t ∧ Changed s.external t.external SetupArea ∧
      Scanning t i e 0x1814 6 (dword s 12) := by
  obtain ⟨a,h⟩ := validate site mem words row sp index
  obtain ⟨b,p⟩ := prepare h.site (h.delta.live mem) (h.bp.trans bp) h.ptr
  have prior : Changed s.external b.external SetupArea :=
    (h.delta.widen (by unfold Below SetupArea StackBelow; intros; omega)).trans
      (p.diff.widen (by unfold LocalsArea SetupArea StackBelow; intros; omega))
  have current := prior.live mem
  have table := words.kept prior (by unfold SetupArea StackBelow; intros; omega)
  have spb : stackPtr b = 0x103feff30 := (p.same 4 (by decide)).trans (h.sp.trans sp)
  obtain ⟨c,ready,path,top,kept,delta,copied⟩ :=
    copyCall p.site current (entry_here current table row.index) spb p.arg p.ptr (by rw [p.len,h.size])
  have size : gpr c 13 = word e.path.bytes.length := by
    rw [kept 13 (by decide),p.same 13 (by decide),h.size]
  obtain ⟨t,q,ptr,count,rest⟩ :=
    beginScan ready (List.mem_of_getElem? row.index) size ((kept 12 (by decide)).trans p.scratch)
  have total : Changed s.external t.external SetupArea := by
    rw [q.mem]
    exact prior.trans (delta.widen (by unfold CopyArea Below SetupArea StackBelow; intros; omega))
  refine ⟨t,((h.path.join p.path).join path).join (.ofLocal q.route),total,
    ⟨total.live mem,words.kept total (by unfold SetupArea StackBelow; intros; omega),
      row.index,?_,?_,?_,?_⟩,q.toSite,(rest 13 (by decide)).trans size,ptr,count,?_,?_⟩
  · exact (rest 4 (by decide)).trans (top.trans spb)
  · rw [rest 5 (by decide),kept 5 (by decide),p.same 5 (by decide),h.bp,bp]
  · rw [rest 3 (by decide),kept 3 (by decide),p.same 3 (by decide),h.index]
  · rw [rest 14 (by decide),kept 14 (by decide),p.same 14 (by decide),h.offset]
  · rw [q.mem]; exact copied
  · have locals := p.locals.kept delta
    rw [dword,h.success] at locals
    rw [q.mem]
    exact locals

end JobChannel.HTTPS.Agent.ProcessTools.Installer
