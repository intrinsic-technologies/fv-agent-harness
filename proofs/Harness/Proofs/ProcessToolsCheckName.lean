import Harness.Proofs.ProcessToolsPrefix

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
open _root_.JobChannel.Harness (literal)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u : CPU} {i : Nat} {e : Entry}

private theorem pinnedName (h : e ∈ manifest) :
    (e.path.bytes ++ [0]).take 6 = literal "/work/" ∧ e.path.bytes.length < 256 := by
  simp only [manifest,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem compareCall (site : Binary.Site installer s 0x17bf)
    (mem : Loaded s.external) (row : EntryHere s.external i e)
    (sp : stackPtr s = 0x103feff30) (arg : gpr s 7 = pcAt e.addr)
    (ptr : gpr s 6 = 0x10000310e) (six : gpr s 2 = 6) :
    ∃ u, Binary.Site installer u 0x17c4 ∧ ParserRoute s u ∧ stackPtr u = stackPtr s ∧
      (∀ r ∈ preserved, gpr u r = gpr s r) ∧ Changed s.external u.external Below ∧
        gpr u 0 = 0 := by
  have room : DataWritable s (pushAddr s) 8 :=
    mem.write (by rw [pushAddr,sp]; unfold Area; decide)
  obtain ⟨a,push⟩ := call17bf_traced site room
  obtain ⟨frame,top,diff⟩ := callee push sp
  have loaded : Loaded a.external := by
    rw [push.mem]
    exact (change _ _ _ (by rw [pushAddr,sp]; decide)).live mem
  have layout := libLayout frame loaded (by rw [top]; decide) strncmpFound
  have start : Binary.Site strncmpCode a 0xfc0 :=
    ⟨push.ready,push.rip,site.wide,loaded.code strncmpFound⟩
  obtain ⟨u,result⟩ := Compare.equal_ret (xs := literal "/work/") start layout (by
    intro t eq
    rw [push.keep 7 (by decide),push.keep 6 (by decide),arg,ptr]
    have contents := (nameString (t := t) row mem (by rw [eq]; exact diff)).src.take 6
    rw [(pinnedName (List.mem_of_getElem? row.index)).1] at contents
    have ok : Loaded t.external := by rw [eq]; exact diff.live mem
    exact ⟨contents,ToolsShared.readOnly ok 0x10e (by decide) (by decide +kernel)⟩)
    (by rw [push.keep 2 (by decide),six]; rfl) (by decide) (by decide) (by decide)
  obtain ⟨ready,path,same,kept⟩ := afterCall site push result (diff.live mem)
  exact ⟨u,ready,path,same,kept,by rw [result.mem]; exact diff,result.value⟩

structure Validated (s t : CPU) (i : Nat) (e : Entry) : Prop where
  site : Binary.Site installer t 0x17cf
  path : ParserRoute s t
  delta : Changed s.external t.external Below
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5
  index : gpr t 3 = word i
  success : gpr t 12 = gpr s 12
  size : gpr t 13 = word e.path.bytes.length
  offset : gpr t 14 = word i <<< 5
  ptr : gpr t 15 = pcAt e.addr

theorem validate (site : Binary.Site installer s 0x1770) (mem : Loaded s.external)
    (words : DataWords s.external) (row : EntryHere s.external i e)
    (sp : stackPtr s = 0x103feff30) (index : gpr s 3 = word i) :
    ∃ u, Validated s u i e := by
  obtain ⟨t,h⟩ := measure site mem row sp index
  have small := (pinnedName (List.mem_of_getElem? row.index)).2
  obtain ⟨a,p,x,y,n,z,save⟩ :=
    compareArgs_traced h.site (by rw [h.size,natWord (by omega)]; exact small)
  have same : Changed s.external a.external Below := by rw [p.mem]; exact h.delta
  have loaded := same.live mem
  have again := entry_here loaded (words.kept same (by unfold Below StackBelow; intros; omega)) row.index
  have spa : stackPtr a = stackPtr s := (save 4 (by decide)).trans h.sp
  obtain ⟨b,ready,path,top,kept,delta,value⟩ :=
    compareCall p.toSite loaded again (spa.trans sp) (x.trans h.ptr) y n
  obtain ⟨u,q,regs⟩ := comparePassed_traced ready (by rw [dword,value]; rfl)
  have rest : ∀ r ∈ ([3,5,12,14,15] : List Reg), gpr u r = gpr t r := by
    intro r hr
    have has : ∀ r ∈ ([3,5,12,14,15] : List Reg),
        r ∈ preserved ∧ r ∈ ([3,4,5,12,14,15] : List Reg) := by decide
    rw [regs,kept r (has r hr).1,save r (has r hr).2]
  refine ⟨u,q.toSite,((h.path.join (.ofLocal p.route)).join path).join (.ofLocal q.route),?_,?_,
    (rest 5 (by decide)).trans h.bp,(rest 3 (by decide)).trans h.index,
    (rest 12 (by decide)).trans h.success,?_,(rest 14 (by decide)).trans h.offset,
    (rest 15 (by decide)).trans h.ptr⟩
  · rw [q.mem]
    exact same.trans delta
  · change gpr u 4 = _
    rw [regs]
    exact top.trans spa
  · rw [regs,kept 13 (by decide),z,h.size]

end JobChannel.HTTPS.Agent.ProcessTools.Installer
