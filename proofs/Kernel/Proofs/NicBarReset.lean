import Kernel.Proofs.NicBarSetup

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Service Service.Shadow
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {cfg : Ena.Config} {m : Ram} {off : Nat}

def clearWords : List Nat :=
  [Reg.aqBase, Reg.aqBase + 4, Reg.aqCaps, Reg.acqBase, Reg.acqBase + 4,
    Reg.acqCaps, Reg.acqTail, Reg.mmioResp, Reg.mmioResp + 4, Reg.intrMask,
    Reg.aenqCaps, Reg.aenqBase, Reg.aenqBase + 4]

private theorem clear_bound : ∀ k ∈ clearWords, k + 4 ≤ barSize := by decide
private theorem clear_apart :
    ∀ k ∈ clearWords, ∀ j ∈ clearWords, k ≠ j → k + 4 ≤ j ∨ j + 4 ≤ k := by decide

private theorem clears (s : Kernel.Proofs.Checked.Ena.Step cfg m) (xs : List Nat) (sub : ∀ k ∈ xs, k ∈ clearWords) :
    let t := xs.foldl (fun r k => setReg r k 0) s
    t.nic = s.nic ∧ ∀ k ∈ clearWords,
      k ∈ xs ∨ Contains cfg s.ram k (octets 0) → Contains cfg t.ram k (octets 0) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,fun _ _ h => h.resolve_left (List.not_mem_nil)⟩
  | cons j xs ih =>
    have hj := sub j (.head _)
    obtain ⟨eq,zeros⟩ := ih (setReg s j 0) (fun k hk => sub k (.tail _ hk))
    refine ⟨eq.trans (write s (clear_bound j hj) 0).1,?_⟩
    intro k hk old
    apply zeros k hk
    by_cases hit : j = k
    · subst k
      exact .inr (written s (clear_bound j hj) 0)
    rcases old with mem | prev
    · exact .inl ((List.mem_cons.mp mem).resolve_left (Ne.symm hit))
    · have same := untouched s (clear_bound j hj) 0 (clear_bound k hk) (clear_apart j hj k hk hit)
      exact .inr (fun i hi => (same _ hi).trans (prev i hi))

theorem reset_regs (s : Kernel.Proofs.Checked.Ena.Step cfg m) (idle : s.nic.ctrl.txPending = []) :
    let t := reset s 1
    t.nic = { resetting := true } ∧
    regWord cfg t.ram Reg.mmioResp 8 = 0 ∧
    regWord cfg t.ram Reg.devSts 4 = 9 ∧
    ∀ k ∈ clearWords, Contains cfg t.ram k (octets 0) := by
  let a : Kernel.Proofs.Checked.Ena.Step cfg m := { s with nic := { resetting := true } }
  let b := clearWords.foldl (fun r k => setReg r k 0) a
  have eq : reset s 1 = setReg b Reg.devSts 9 := by
    dsimp only [reset]
    have empty : (!s.nic.ctrl.txPending.isEmpty) = false := by rw [idle]; rfl
    rw [empty,Bool.and_false]
    rfl
  have sts : Reg.devSts + 4 ≤ barSize := by decide
  have apart : ∀ k ∈ clearWords, Reg.devSts + 4 ≤ k ∨ k + 4 ≤ Reg.devSts := by decide
  obtain ⟨nic,cleared⟩ := clears a clearWords (fun _ h => h)
  have zeros (k : Nat) (hk : k ∈ clearWords) :
      Contains cfg (setReg b Reg.devSts 9).ram k (octets 0) := by
    have keep := untouched b sts 9 (clear_bound k hk) (apart k hk)
    exact fun i hi => (keep i hi).trans (cleared k hk (.inl hk) i hi)
  rw [eq]
  exact ⟨(write b sts 9).1.trans nic,
    pair_reg (zeros Reg.mmioResp (by decide)) (zeros (Reg.mmioResp+4) (by decide)),
    current b sts (by decide),zeros⟩

theorem reset_release (s : Kernel.Proofs.Checked.Ena.Step cfg m) (active : s.nic.resetting = true)
    (idle : s.nic.ctrl.txPending = []) :
    let t := reset s 0
    t.nic = { resetFinished := true } ∧ regWord cfg t.ram Reg.devSts 4 = 1 ∧
      regWord cfg t.ram Reg.mmioResp 8 = regWord cfg s.ram Reg.mmioResp 8 := by
  let a : Kernel.Proofs.Checked.Ena.Step cfg m := {s with nic := {resetFinished := true}}
  have eq : reset s 0 = setReg a Reg.devSts 1 := by
    dsimp only [reset]
    have empty : (!s.nic.ctrl.txPending.isEmpty) = false := by rw [idle]; rfl
    rw [active,empty,Bool.and_false]
    rfl
  have sts : Reg.devSts + 4 ≤ barSize := by decide
  rw [eq]
  refine ⟨(write a sts 1).1,current a sts (by decide),?_⟩
  have same : readBytes (setReg a Reg.devSts 1).ram (cfg.mmioBase.toNat + Reg.mmioResp) 8 =
      readBytes s.ram (cfg.mmioBase.toNat + Reg.mmioResp) 8 := by
    apply read_agree
    intro i hi
    have b := bar_bound cfg
    have bound : Reg.mmioResp + 8 ≤ barSize := by decide
    have sep : Reg.devSts + 4 ≤ Reg.mmioResp := by decide
    rw [(write a sts 1).2,peek_put _ _ _ _ _ (by omega),addr_nat (by omega),
      ite_eq_right (by omega)]
  rw [regWord,regWord,same]

end Kernel.Proofs.Direct.NicBar
