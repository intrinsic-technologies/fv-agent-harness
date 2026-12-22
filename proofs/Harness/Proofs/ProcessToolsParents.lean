import Harness.Proofs.ProcessToolsScan

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word successor distinct)
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : CPU} {i j k next idx : Nat} {e : Entry} {v : BitVec 32}

private theorem Scanning.move (h : Scanning s i e j k v)
    (p : ToolsTrace.Cursor installer s t next) (count : gpr t 12 = word idx)
    (same : ∀ r ∈ ([3,4,5,6,13,14] : List Reg), gpr t r = gpr s r) :
    Scanning t i e next idx v := by
  refine ⟨⟨?_,?_,h.entry,(same 4 (by decide)).trans h.sp,(same 5 (by decide)).trans h.bp,
      (same 3 (by decide)).trans h.index,(same 14 (by decide)).trans h.offset⟩,
    p.toSite,(same 13 (by decide)).trans h.size,(same 6 (by decide)).trans h.ptr,count,?_,?_⟩
  · rw [p.mem]; exact h.mem
  · rw [p.mem]; exact h.words
  · rw [p.mem]; exact h.bytes
  · rw [p.mem]; exact h.locals

theorem Scanning.location (h : Scanning s i e j k v) (lt : k < e.path.bytes.length) :
    gpr s 12 + (gpr s 6 <<< 0) + 0 = bump 0x10002c0d0 k ∧
      Area (bump 0x10002c0d0 k) 1 := by
  have hi := (pathLength (List.mem_of_getElem? h.entry)).2
  have addr : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  constructor
  · rw [h.counter,h.ptr,BitVec.shiftLeft_zero,BitVec.add_comm (word k)]
    exact BitVec.add_zero _
  · unfold Area
    rw [bump_nat _ _ (by omega)]
    omega

theorem Scanning.inspect (h : Scanning s i e 0x1814 k v) (lt : k < e.path.bytes.length) :
    ∃ t, ParserRoute s t ∧ t.external = s.external ∧ Scanning t i e
      (if e.path.bytes[k]? = some 47 then 0x181b else 0x180c) k v := by
  obtain ⟨pos,area⟩ := h.location lt
  obtain ⟨t,p,regs⟩ := checkSlash_traced h.site (by rw [pos]; exact h.mem.read area)
  have load := resident8 h.bytes k (by rw [List.length_append]; omega)
  rw [List.getElem_append_left lt] at load
  have cond : ∀ b : UInt8,
      (if !(b.toBitVec == (0x2f#8)) then (0x180c : Nat) else 0x181b) =
      (if some b = some 47 then 0x181b else 0x180c) := by decide
  rw [pos,load,cond] at p
  rw [List.getElem?_eq_getElem lt]
  exact ⟨t,.ofLocal p.route,p.mem,h.move p (by rw [regs,h.counter]) (by intro r _; rw [regs])⟩

def scanPC (e : Entry) (k : Nat) := if k = e.path.bytes.length then 0x1842 else 0x1814

theorem Scanning.inc (h : Scanning s i e 0x180c k v) (lt : k < e.path.bytes.length) :
    ∃ t, ParserRoute s t ∧ t.external = s.external ∧ Scanning t i e (scanPC e (k+1)) (k+1) v := by
  have hi := (pathLength (List.mem_of_getElem? h.entry)).2
  obtain ⟨a,pa,ga⟩ := at180c h.site.tracked
  obtain ⟨b,pb,gb,f⟩ := at180f pa
  obtain ⟨t,pt,gt⟩ := at1812 pb
  have inc : gpr a 12 = word (k+1) := by rw [ga,← successor,← h.counter]; rfl
  have len : gpr a 13 = word e.path.bytes.length := by rw [ga]; exact h.size
  have eq : word e.path.bytes.length = word (k+1) ↔ k+1 = e.path.bytes.length := by
    constructor
    · intro w
      by_cases ne : k+1 = e.path.bytes.length
      · exact ne
      · exact (distinct (by omega) (by omega) (Ne.symm ne) w).elim
    · intro same; rw [same]
  simp only [f,len,inc,beq_iff_eq,eq] at pt
  refine ⟨t,.ofLocal pt.route,pt.mem,h.move pt (by rw [gt,gb,inc]) ?_⟩
  intro r hr
  rw [gt,gb,ga]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Scanning.run {stop : Nat} (h : Scanning s i e (scanPC e k) k v)
    (le : k ≤ stop) (hi : stop ≤ e.path.bytes.length)
    (plain : ∀ q, k ≤ q → q < stop → e.path.bytes[q]? ≠ some 47) :
    ∃ t, ParserRoute s t ∧ t.external = s.external ∧ Scanning t i e (scanPC e stop) stop v := by
  induction stop with
  | zero =>
    have n : k = 0 := by omega
    subst k
    exact ⟨s,.nil _,rfl,h⟩
  | succ stop ih =>
    by_cases last : k = stop+1
    · rw [← last]
      exact ⟨s,.nil _,rfl,h⟩
    have lo : k ≤ stop := by omega
    obtain ⟨a,path,ma,scan⟩ := ih lo (by omega) (fun q l r => plain q l (by omega))
    rw [scanPC,ite_eq_right (by omega)] at scan
    obtain ⟨b,head,mb,flag⟩ := scan.inspect (by omega)
    rw [ite_eq_right (plain stop lo (by omega))] at flag
    obtain ⟨t,tail,mt,done⟩ := flag.inc (by omega)
    exact ⟨t,(path.join head).join tail,mt.trans (mb.trans ma),done⟩

end JobChannel.HTTPS.Agent.ProcessTools.Installer
