import Harness.Proofs.ProcessToolsSeparator
import Harness.Proofs.ProcessToolsWrap

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs ToolsEffects
open ToolsElf (wrapperCode wrapperFound)
open _root_.JobChannel.Harness (literal)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u : CPU} {i : Nat} {e : Entry} {v : BitVec 32}

structure ParentCall (s t : CPU) : Prop where
  site : Binary.Site installer t 0x182a
  path : ParserRoute s t
  diff : Changed s.external t.external (SpanAt 0x10002c0d9 1)
  same : ∀ r ∈ libFixed, gpr t r = gpr s r
  bp : gpr t 5 = gpr s 5
  nr : gpr t 7 = 12
  ptr : gpr t 6 = 0x10002c0d0
  mode : gpr t 2 = 493
  name : Resident t.external 0x10002c0d0 (literal "/work/bin" ++ [0])

private theorem terminate (m : Mem) (live : Loaded m)
    (prefixBytes : Resident m 0x10002c0d0 (literal "/work/bin")) :
    Resident (memStore m (bump 0x10002c0d0 9) (0#8)) 0x10002c0d0
      (literal "/work/bin" ++ [0]) := by
  have saved := live.snoc (b := (0 : UInt8)) prefixBytes (by unfold Area; decide) (by decide)
  rw [show (literal "/work/bin").length = 9 by decide,
    show (0 : UInt8).toBitVec = 0#8 from rfl] at saved
  exact saved

theorem Scanning.terminateName (h : Scanning s i e 0x181b 9 v) (parent : hasParent e) :
    ∃ t, ParentCall s t := by
  obtain ⟨take,lt⟩ := (separators (List.mem_of_getElem? h.entry)).1 parent
  obtain ⟨pos,area⟩ := h.location lt
  obtain ⟨a,put⟩ := store181b_traced h.site (by rw [pos]; exact h.mem.write area)
  rw [pos] at put
  have delta : Changed s.external a.external (SpanAt 0x10002c0d9 1) := by
    rw [put.mem]
    exact change _ _ _ (by decide)
  have head := h.bytes.head.take 9
  rw [take] at head
  have name : Resident a.external 0x10002c0d0 (literal "/work/bin" ++ [0]) := by
    rw [put.mem]
    exact terminate s.external h.mem head
  have site : Binary.Site installer a 0x1820 :=
    ⟨put.ready,put.rip,h.site.wide,(delta.live h.mem).code installerFound⟩
  obtain ⟨b,pb,gb⟩ := at1820 site.tracked
  obtain ⟨t,pt,gt⟩ := at1825 pb
  refine ⟨t,pt.toSite,(ParserRoute.one h.site.rip put.trace).join (.ofLocal pt.route),
    by rw [pt.mem]; exact delta,?_,?_,?_,?_,?_,by rw [pt.mem]; exact name⟩
  · intro r hr
    rw [gt,gb,put.regs]
    simp only [libFixed,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rw [gt,gb,put.regs]; rfl
  · rw [gt,gb]; rfl
  · rw [gt,gb,put.regs]; exact h.ptr
  · rw [gt]; rfl

structure ParentTrap (t a u : CPU) : Prop where
  push : ToolsTrace.Pushed t a 0x2250 (pcAt 0x182f)
  layout : LibLayout wrapperCode a
  atTrap : LibAt wrapperCode a u 0x225d (libSpill a)
  diff : Changed t.external u.external Below
  nr : gpr u 0 = 12
  ptr : gpr u 7 = 0x10002c0d0
  mode : gpr u 6 = 493
  name : Resident u.external 0x10002c0d0 (literal "/work/bin" ++ [0])

theorem ParentCall.trap (h : ParentCall s t) (mem : Loaded s.external)
    (sp : stackPtr s = 0x103feff30) : ∃ a u, ParentTrap t a u := by
  have live := h.diff.live mem
  have st : stackPtr t = 0x103feff30 := (h.same 4 (by decide)).trans sp
  obtain ⟨a,push⟩ := call182a_traced h.site
    (live.write (by rw [pushAddr,st]; unfold Area; decide))
  obtain ⟨frame,top,diff⟩ := callee push st
  have loaded : Loaded a.external := by
    rw [push.mem]
    exact (change _ _ _ (by rw [pushAddr,st]; decide)).live live
  have layout := libLayout frame loaded (by rw [top]; decide) wrapperFound
  obtain ⟨u,pos,nr,ptr,mode⟩ :=
    Wrapper.enter ⟨push.ready,push.rip,h.site.wide,loaded.code wrapperFound⟩ layout
  have delta : Changed t.external u.external Below := by rw [pos.mem]; exact diff
  refine ⟨a,u,push,layout,pos,delta,nr.trans ((push.keep 7 (by decide)).trans h.nr),
    ptr.trans ((push.keep 6 (by decide)).trans h.ptr),
    mode.trans ((push.keep 2 (by decide)).trans h.mode),?_⟩
  apply delta.bytes h.name (by decide)
  have bound : (0x10002c0d0 : Word).toNat + (literal "/work/bin" ++ [0]).length = 0x10002c0da := by decide
  unfold Below StackBelow
  intros
  omega

end JobChannel.HTTPS.Agent.ProcessTools.Installer
