import Harness.Proofs.ProcessToolsManifest

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word)
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u : CPU} {i j dest ret : Nat} {m : Mem} {e : Entry}
  {c : Region} {val : Word}

abbrev Below := StackBelow 0x103feff30

theorem nameRange (h : e ∈ manifest) :
    Area (pcAt e.addr) (e.path.bytes ++ [0]).length ∧ 0 ∉ e.path.bytes ∧
    (pcAt e.addr).toNat + (e.path.bytes ++ [0]).length ≤ 0x10000b670 := by
  simp only [manifest,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> unfold Area <;> decide +kernel

theorem nameString (row : EntryHere s.external i e) (mem : Loaded s.external)
    (d : Changed s.external t.external Below) : CStringAt t (pcAt e.addr) e.path.bytes := by
  obtain ⟨ok,noZero,limit⟩ := nameRange (List.mem_of_getElem? row.index)
  have bytes := d.bytes row.path (by omega) (by unfold Below StackBelow; intros; omega)
  exact ⟨(d.live mem).bytes bytes ok,noZero⟩

theorem callee (push : ToolsTrace.Pushed s a dest (pcAt ret))
    (sp : stackPtr s = 0x103feff30) :
    ToolsShared.Room a ∧ stackTop a = pcAt ret ∧ Changed s.external (libSpill a) Below := by
  have pushed : pushAddr s = 0x103feff28 := by rw [pushAddr,sp]; rfl
  have room : ToolsShared.Room a := by unfold ToolsShared.Room; rw [push.sp,pushed]; decide
  have addr : pushAddr a = 0x103feff20 := by rw [pushAddr,push.sp,pushed]; rfl
  have first : Changed s.external a.external Below := by
    rw [push.mem,pushed]
    exact (change _ _ _ (by decide)).widen (by
      have : (0x103feff28 : Word).toNat = 0x103feff28 := rfl
      unfold SpanAt Below StackBelow
      intros
      omega)
  refine ⟨room,?_,first.trans ((spill room).widen ?_)⟩
  · change memLoad a.external (stackPtr a) 64 = _
    rw [push.sp,push.slot]
  · have : (0x103feff20 : Word).toNat = 0x103feff20 := rfl
    rw [addr]
    unfold SpanAt Below StackBelow
    intros
    omega

theorem afterCall (site : Binary.Site installer s j)
    (push : ToolsTrace.Pushed s a dest (pcAt ret)) (result : TracedReturned c a u m val)
    (loaded : Loaded m)
    (low : (pcAt j).toNat < 0x1000018d9 := by decide) (early : Early c := by decide) :
    Binary.Site installer u ret ∧ ParserRoute s u ∧ stackPtr u = stackPtr s ∧
      ∀ r ∈ preserved, gpr u r = gpr s r := by
  have ip : u.RIP = pcAt ret := by
    rw [result.rip]
    change memLoad a.external (stackPtr a) 64 = _
    rw [push.sp,push.slot]
  have mem : Loaded u.external := by rw [result.mem]; exact loaded
  have path := ParserRoute.ofFlow (result.path.resume (by rw [ip]; exact push.resume)) early
  refine ⟨⟨result.ready,ip,site.wide,mem.code installerFound⟩,
    (ParserRoute.one site.rip push.trace low).join path,?_,?_⟩
  · rw [result.sp,push.sp,pushAddr,BitVec.sub_add_cancel]
  · intro r hr
    have n : ∀ x ∈ preserved, x ≠ 4 := by decide
    rw [result.saved r hr,push.keep r (by simpa using n r hr)]

theorem lengthCall (site : Binary.Site installer s 0x1785)
    (mem : Loaded s.external) (row : EntryHere s.external i e)
    (sp : stackPtr s = 0x103feff30) (arg : gpr s 7 = pcAt e.addr) :
    ∃ u, Binary.Site installer u 0x178a ∧ ParserRoute s u ∧ stackPtr u = stackPtr s ∧
      (∀ r ∈ preserved, gpr u r = gpr s r) ∧ Changed s.external u.external Below ∧
        gpr u 0 = word e.path.bytes.length := by
  have room : DataWritable s (pushAddr s) 8 :=
    mem.write (by rw [pushAddr,sp]; unfold Area; decide)
  obtain ⟨a,push⟩ := call1785_traced site room
  obtain ⟨frame,top,diff⟩ := callee push sp
  have loaded : Loaded a.external := by
    rw [push.mem]
    exact (change _ _ _ (by rw [pushAddr,sp]; decide)).live mem
  have layout := libLayout frame loaded (by rw [top]; decide) strlenFound
  have start : Binary.Site strlenCode a 0xf70 :=
    ⟨push.ready,push.rip,site.wide,loaded.code strlenFound⟩
  obtain ⟨u,result⟩ := strlen_ret_traced (xs := e.path.bytes) start layout (by
    intro t eq
    rw [push.keep 7 (by decide),arg]
    exact nameString row mem (by rw [eq]; exact diff))
  obtain ⟨ready,path,same,kept⟩ := afterCall site push result (diff.live mem)
  exact ⟨u,ready,path,same,kept,by rw [result.mem]; exact diff,result.value⟩

private theorem rowAddress (h : manifest[i]? = some e) :
    (word i <<< 5) + (0x10000c020#64 <<< 0) + 0 = pcAt (entryAddress i) ∧
      Area (pcAt (entryAddress i)) 8 := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  change i < 4 at lt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    unfold Area <;> decide +kernel

structure Measured (s t : CPU) (i : Nat) (e : Entry) : Prop where
  site : Binary.Site installer t 0x178a
  path : ParserRoute s t
  delta : Changed s.external t.external Below
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5
  index : gpr t 3 = word i
  success : gpr t 12 = gpr s 12
  offset : gpr t 14 = word i <<< 5
  ptr : gpr t 15 = pcAt e.addr
  size : gpr t 0 = word e.path.bytes.length

theorem measure (h : Binary.Site installer s 0x1770) (mem : Loaded s.external)
    (row : EntryHere s.external i e) (sp : stackPtr s = 0x103feff30)
    (index : gpr s 3 = word i) : ∃ t, Measured s t i e := by
  obtain ⟨addr,ok⟩ := rowAddress row.index
  obtain ⟨a,p,ptr,off,saved,unchanged⟩ := loadPath_traced h (by rw [index,addr]; exact mem.read ok)
  rw [index,addr,row.pathWord] at ptr
  have spa : stackPtr a = stackPtr s := unchanged 4 (by decide)
  have now : Loaded a.external := by rw [p.mem]; exact mem
  have current : EntryHere a.external i e := by rw [p.mem]; exact row
  obtain ⟨t,site,path,top,kept,delta,val⟩ := lengthCall p.toSite now current (spa.trans sp) ptr
  refine ⟨t,site,(ParserRoute.ofLocal p.route).join path,?_,top.trans spa,?_,?_,?_,?_,?_,val⟩
  · rw [p.mem] at delta
    exact delta
  · rw [kept 5 (by decide),unchanged 5 (by decide)]
  · rw [kept 3 (by decide),unchanged 3 (by decide),index]
  · rw [kept 12 (by decide),unchanged 12 (by decide)]
  · rw [kept 14 (by decide),off,index]
  · rw [kept 15 (by decide),saved,ptr]

end JobChannel.HTTPS.Agent.ProcessTools.Installer
