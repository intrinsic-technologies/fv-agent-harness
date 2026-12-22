import Harness.Proofs.ProcessWorkOpenSpec
import Harness.Proofs.ProcessWorkWriteSpec

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessWorkWrite

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open Harness.Proofs.ProcessToolFiles
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.Harness

variable {r : KernelRun} {k n j l : Nat} {data : Bytes}

def opening (a : Tools.Action) (ok : Bool) : Workspace.Attempt :=
  ⟨.openFile 2 (Workspace.work a.first) Workspace.replaceFlags 420,ok⟩

def chunk (data : Bytes) (amount : Nat) : Workspace.Attempt :=
  ⟨.write 2 data amount, decide (0 < amount)⟩

private theorem uniqueAnswer {t u : Nat}
    (one : Files.Applied r.state j t) (two : Files.Applied r.state j u) : t = u := by
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · exact (two.first t one.order lt one.pc).elim
  · exact eq
  · exact (one.first u two.order gt two.pc).elim

private theorem sign (x : BitVec 64) : x.toInt < 0 ↔ 2^63 ≤ x.toNat := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem chooseOpen (two : ProcessWorkspace.OpenTwo r k n) (a : Tools.Action)
    (lo : k ≤ j) (hi : j < k+n) (call : Call Spec.Runtime.large r.state 1 j)
    (nr : (r.state j).cpu.GPR[0] = 4) :
    ∃ ok, Reported r j (k+n) (opening a ok) := by
  by_cases answered : ∃ t ≤ k+n, Files.Applied r.state j t
  · obtain ⟨t,bound,app⟩ := answered
    by_cases err : (r.state t).cpu.GPR[0].toInt < 0
    · refine ⟨false,?_⟩
      intro u _ other
      rw [← uniqueAnswer app other]
      exact ⟨(sign _).mp err,by simp [opening]⟩
    · refine ⟨true,?_⟩
      intro u _ other
      rw [← uniqueAnswer app other]
      exact ⟨two j lo hi call nr t bound app (by omega),by simp [opening]⟩
  · exact ⟨false,fun t hi app => (answered ⟨t,hi,app⟩).elim⟩

theorem openResult {a : Tools.Action} {ok : Bool}
    (reported : Reported r j (k+n) (opening a ok))
    (answer : ∃ t ≤ k+n, Files.Applied r.state j t ∧
      (r.state l).cpu.GPR[0] = (r.state t).cpu.GPR[0]) :
    (ok = false ∧ (r.state l).cpu.GPR[0].toInt < 0) ∨
    (ok = true ∧ (r.state l).cpu.GPR[0] = 2) := by
  obtain ⟨t,hi,app,eq⟩ := answer
  have result := (reported t hi app).1
  rw [eq]
  cases ok with
  | false => exact .inl ⟨rfl,(sign _).mpr result⟩
  | true => exact .inr ⟨rfl,BitVec.eq_of_toNat_eq result⟩

theorem chooseChunk (history : Files.History Spec.Runtime.large r.state k (k+n))
    (lo : k ≤ j) (call : Call Spec.Runtime.large r.state 1 j)
    (args : Arguments (r.state j) 1 (.write 2 data 0)) (nonempty : data ≠ []) :
    ∃ amount, amount ≤ count data ∧ Reported r j (k+n) (chunk data amount) := by
  by_cases answered : ∃ t ≤ k+n, Files.Applied r.state j t
  · obtain ⟨t,hi,app⟩ := answered
    by_cases err : (r.state t).cpu.GPR[0].toInt < 0
    · refine ⟨0,Nat.zero_le _,?_⟩
      intro u _ other
      rw [← uniqueAnswer app other]
      exact ⟨(sign _).mp err,by simp [chunk]⟩
    have effect := (history.applied 1 j t lo hi call (arguments_number args) app).result.resolve_left err
    have nr : (r.state j).cpu.GPR[0].toNat = 1 := args.1
    have len : (r.state j).cpu.GPR[2].toNat = data.length := args.2.2.2.1
    rw [Files.Success,nr] at effect
    obtain ⟨_,_,_,_,_,_,limit,zero,_⟩ := effect
    rw [len] at limit zero
    have bound : (r.state t).cpu.GPR[0].toNat ≤ count data := limit
    have pos : 0 < (r.state t).cpu.GPR[0].toNat :=
      Nat.pos_of_ne_zero fun eq => nonempty (List.length_eq_zero_iff.mp (zero eq))
    refine ⟨_,bound,?_⟩
    intro u _ other
    rw [← uniqueAnswer app other]
    exact ⟨by simp only [chunk,KernelRamfs.ResultAt,decide_eq_true_eq,pos,↓reduceIte]; exact ⟨trivial,bound⟩,
      by simp [chunk]⟩
  · exact ⟨0,Nat.zero_le _,fun t hi app => (answered ⟨t,hi,app⟩).elim⟩

theorem chooseClose :
    ∃ ok, Reported r j (k+n) ⟨.close 2, ok⟩ := by
  by_cases answered : ∃ t ≤ k+n, Files.Applied r.state j t
  · obtain ⟨t,_,app⟩ := answered
    refine ⟨decide ((r.state t).cpu.GPR[0].toNat < 2^63),?_⟩
    intro u _ other
    rw [← uniqueAnswer app other]
    refine ⟨?_,by simp⟩
    simp only [KernelRamfs.ResultAt,decide_eq_true_eq]
    split <;> omega
  · exact ⟨false,fun t hi app => (answered ⟨t,hi,app⟩).elim⟩

theorem chunkResult {amount : Nat}
    (reported : Reported r j (k+n) (chunk data amount))
    (answer : ∃ t ≤ k+n, Files.Applied r.state j t ∧
      (r.state l).cpu.GPR[0] = (r.state t).cpu.GPR[0]) :
    (amount = 0 ∧ (r.state l).cpu.GPR[0].toInt < 0) ∨
    (0 < amount ∧ (r.state l).cpu.GPR[0].toInt = amount ∧ amount ≤ count data) := by
  obtain ⟨t,hi,app,eq⟩ := answer
  have result := (reported t hi app).1
  rw [eq]
  by_cases pos : 0 < amount
  · simp only [chunk,KernelRamfs.ResultAt,decide_eq_true_eq,pos,↓reduceIte] at result
    have bound := result.2
    unfold count chunkMax at bound
    have small : 2 * (r.state t).cpu.GPR[0].toNat < 2^64 := by
      rw [result.1]
      omega
    exact .inr ⟨pos,by rw [BitVec.toInt_eq_toNat_of_lt small,result.1],result.2⟩
  · simp only [chunk,KernelRamfs.ResultAt,decide_eq_true_eq,pos,↓reduceIte] at result
    exact .inl ⟨by omega,(sign _).mpr result⟩

end Harness.Proofs.ProcessWorkWrite
