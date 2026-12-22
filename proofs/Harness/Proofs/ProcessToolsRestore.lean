import Harness.Proofs.ProcessToolsWrapBack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u b y : CPU} {m m' : Mem} {e : Entry} {i : Nat} {v : BitVec 32}

theorem ParentArea.sub {j : Nat} (h : ParentArea j) : CopyArea j := by
  have start : (0x10002c0d9 : Word).toNat = 0x10002c0d9 := rfl
  rcases h with below | byte
  · exact .inl below
  · right
    unfold SpanAt at byte
    omega

private theorem slash (h : Scanning s i e 0x181b 9 v) (parent : hasParent e)
    (d : Changed s.external m ParentArea) (mem : Loaded m) :
    Resident (memStore m 0x10002c0d9 (47#8)) 0x10002c0d0 (e.path.bytes ++ [0]) := by
  have row := List.mem_of_getElem? h.entry
  obtain ⟨name,sep⟩ := separators row
  have lt := (name parent).2
  have written := mem.put 0x10002c0d9 47 (by unfold Area; decide)
  have delta : Changed s.external (memStore m 0x10002c0d9 (47#8)) ParentArea :=
    d.trans ((change _ _ _ (by decide)).widen (fun _ h => Or.inr h))
  intro j bound
  by_cases eq : j = 9
  · subst j
    have ch := (sep 9 (by decide) lt).mpr ⟨parent,rfl⟩
    rw [List.getElem?_eq_getElem lt,Option.some.injEq] at ch
    rw [List.getElem_append_left lt,ch]
    exact written 0 (by decide)
  have low : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have mid : (0x10002c0d9 : Word).toNat = 0x10002c0d9 := rfl
  have size := (pathLength row).2
  have limit : j < 256 := by rw [List.length_append,List.length_singleton] at bound; omega
  have free : ¬ ParentArea (bump 0x10002c0d0 j).toNat := by
    rw [bump_nat _ _ (by omega)]
    unfold ParentArea Below StackBelow SpanAt
    omega
  rw [delta.keep _ free]
  exact h.bytes j bound

private theorem restore (h : Scanning s i e 0x181b 9 v) (parent : hasParent e)
    (site : Binary.Site installer y 0x1800) (diff : Changed s.external y.external ParentArea)
    (regs : ∀ r ∈ ([3,4,5,12,13,14,15] : List Reg), gpr y r = gpr s r) :
    ∃ t, ParserRoute y t ∧ Changed s.external t.external CopyArea ∧
      Scanning t i e 0x180c 9 v := by
  obtain ⟨a,pa,ga⟩ := at1800 site.tracked
  have delta : Changed s.external a.external ParentArea := by rw [pa.mem]; exact diff
  have mem := delta.live h.mem
  have pos : gpr a 12 + (gpr a 6 <<< 0) + 0 = 0x10002c0d9 := by
    rw [ga]
    change gpr y 12 + (0x10002c0d0#64 <<< 0) + 0 = _
    rw [regs 12 (by decide),h.counter]; rfl
  obtain ⟨t,p⟩ := store1807_traced pa.toSite (mem.write (by rw [pos]; unfold Area; decide))
  rw [pos] at p
  have total : Changed s.external t.external CopyArea := by
    rw [p.mem]
    exact (delta.trans ((change _ _ _ (by decide)).widen (fun _ h => Or.inr h))).widen
      (fun _ h => ParentArea.sub h)
  have live := total.live h.mem
  have back : ∀ r ∈ ([3,4,5,12,13,14,15] : List Reg), gpr t r = gpr s r := by
    intro r hr
    have diff : ∀ r ∈ ([3,4,5,12,13,14,15] : List Reg), r ≠ 6 := by decide
    rw [p.regs,ga,setReg,ite_eq_right (diff r hr),regs r hr]
  refine ⟨t,(ParserRoute.ofLocal pa.route).join (.one pa.rip p.trace),total,
    ⟨live,h.words.kept total (by unfold CopyArea Below StackBelow; intros; omega),
      h.entry,(back 4 (by decide)).trans h.sp,(back 5 (by decide)).trans h.bp,
      (back 3 (by decide)).trans h.index,(back 14 (by decide)).trans h.offset⟩,
    ⟨p.ready,p.rip,site.wide,live.code installerFound⟩,
    (back 13 (by decide)).trans h.size,?_,(back 12 (by decide)).trans h.counter,
    ?_,h.locals.kept total⟩
  · rw [p.regs,ga]; rfl
  · rw [p.mem]; exact slash h parent delta mem

def acceptable (x : Word) : Bool := !x.msb || x == -17

theorem ParentBack.success (h : Scanning s i e 0x181b 9 v) (parent : hasParent e)
    (p : ParentBack s y) (ok : acceptable (gpr y 0)) :
    ∃ t, ParserRoute y t ∧ Changed s.external t.external CopyArea ∧
      Scanning t i e 0x1842 e.path.bytes.length v := by
  obtain ⟨a,pa,regs⟩ := mkdirResult_traced p.site
  unfold acceptable at ok
  rw [ite_eq_left ok] at pa
  obtain ⟨b,pb,d,scan⟩ := restore h parent pa.toSite (by rw [pa.mem]; exact p.delta)
    (by intro r hr; rw [regs,p.regs r hr])
  obtain ⟨t,path,same,done⟩ := scan.afterParent parent
  exact ⟨t,((ParserRoute.ofLocal pa.route).join pb).join path,by rw [same]; exact d,done⟩

end JobChannel.HTTPS.Agent.ProcessTools.Installer
