import Harness.Proofs.ProcessToolsParents

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open ToolsShared ToolsArgs ToolsEffects
open _root_.JobChannel.Harness (literal)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t : CPU} {i : Nat} {e : Entry} {v : BitVec 32}

def hasParent (e : Entry) := e.addr = 0x317f

theorem separators (row : e ∈ manifest) :
    (hasParent e → e.path.bytes.take 9 = literal "/work/bin" ∧ 9 < e.path.bytes.length) ∧
      ∀ j, 6 ≤ j → j < e.path.bytes.length →
        (e.path.bytes[j]? = some 47 ↔ hasParent e ∧ j = 9) := by
  have finite :
      (hasParent e → e.path.bytes.take 9 = literal "/work/bin" ∧ 9 < e.path.bytes.length) ∧
        e.path.bytes.length ≤ 16 ∧
        ∀ j ∈ List.range 16, 6 ≤ j → j < e.path.bytes.length →
          (e.path.bytes[j]? = some 47 ↔ hasParent e ∧ j = 9) := by
    simp only [manifest,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl|rfl|rfl|rfl <;> unfold hasParent <;> decide +kernel
  exact ⟨finite.1,fun j lo hi => finite.2.2 j (List.mem_range.mpr (Nat.lt_of_lt_of_le hi finite.2.1)) lo hi⟩

theorem Scanning.firstParent (h : Scanning s i e 0x1814 6 v) :
    ∃ t, ParserRoute s t ∧ t.external = s.external ∧
      ((hasParent e ∧ Scanning t i e 0x181b 9 v) ∨
       (¬ hasParent e ∧ Scanning t i e 0x1842 e.path.bytes.length v)) := by
  have row := List.mem_of_getElem? h.entry
  have lo := (pathLength row).1
  have first : Scanning s i e (scanPC e 6) 6 v := by
    rw [scanPC,ite_eq_right (by omega)]
    exact h
  obtain ⟨name,sep⟩ := separators row
  by_cases parent : hasParent e
  · have lt := (name parent).2
    obtain ⟨a,p,ma,scan⟩ := first.run (stop := 9) (by decide) (by omega) (by
      intro q low high eq
      exact (Nat.ne_of_lt high) ((sep q low (by omega)).mp eq).2)
    rw [scanPC,ite_eq_right (by omega)] at scan
    obtain ⟨t,path,mt,hit⟩ := scan.inspect lt
    rw [ite_eq_left ((sep _ (by decide) lt).mpr ⟨parent,rfl⟩)] at hit
    exact ⟨t,p.join path,mt.trans ma,.inl ⟨parent,hit⟩⟩
  · obtain ⟨t,path,mt,done⟩ := first.run (stop := e.path.bytes.length) (by omega) (by omega)
      (fun q low high eq => parent ((sep q low high).mp eq).1)
    rw [scanPC,ite_eq_left rfl] at done
    exact ⟨t,path,mt,.inr ⟨parent,done⟩⟩

theorem Scanning.afterParent (h : Scanning s i e 0x180c 9 v) (parent : hasParent e) :
    ∃ t, ParserRoute s t ∧ t.external = s.external ∧ Scanning t i e 0x1842 e.path.bytes.length v := by
  obtain ⟨name,sep⟩ := separators (List.mem_of_getElem? h.entry)
  have lt := (name parent).2
  obtain ⟨a,p,ma,scan⟩ := h.inc lt
  obtain ⟨t,path,mt,done⟩ := scan.run (stop := e.path.bytes.length) lt (by omega) (by
    intro q low high eq
    have := ((sep q (by omega) high).mp eq).2
    omega)
  rw [scanPC,ite_eq_left rfl] at done
  exact ⟨t,p.join path,mt.trans ma,done⟩

end JobChannel.HTTPS.Agent.ProcessTools.Installer
