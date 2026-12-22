import Harness.Proofs.ProcessToolsMainOp
import Harness.Proofs.ProcessToolsMainArguments
import Kernel.Proofs.ProcessFilesWriteRetry

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.UserProcess
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open ToolsShared ToolsEffects Harness.Spec.Runtime Harness.Spec.Headline
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessToolFiles (OpenRecord Reported arguments_number)
open Harness.Proofs.ProcessWorkspace (OpenTwo Receipt)

variable {r : KernelRun} {k n j l stop i off : Nat} {e : Entry} {code : BitVec 64}

structure FileReply (r : KernelRun) (j stop : Nat) (code : BitVec 64) : Prop where
  published : ∀ t ≤ stop, ProcessView.Files.Applied r.state j t → (r.state t).cpu.GPR[0] = code
  source : code = -1 ∨ ∃ t ≤ stop, ProcessView.Files.Applied r.state j t

theorem fileReply (r : KernelRun) (j stop : Nat) : ∃ code, FileReply r j stop code := by
  by_cases hit : ∃ t ≤ stop, ProcessView.Files.Applied r.state j t
  · obtain ⟨t,le,app⟩ := hit
    refine ⟨(r.state t).cpu.GPR[0],?_,.inr ⟨t,le,app⟩⟩
    intro q _ seen
    rcases Nat.lt_trichotomy q t with lt | eq | gt
    · exact (app.first q seen.order lt seen.pc).elim
    · rw [eq]
    · exact (seen.first t app.order gt app.pc).elim
  exact ⟨-1,fun t le app => (hit ⟨t,le,app⟩).elim,.inl rfl⟩

theorem FileReply.resumed (reply : FileReply r j (k+n) code)
    (files : ProcessView.Files.History large r.state k (k+n))
    (lo : k ≤ j) (hi : l ≤ k+n) (call : Call large r.state 1 j)
    (number : ProcessView.Files.Number (r.state j) 1) (edge : Next r.state 1 j l) :
    (r.state l).cpu.GPR[0] = code := by
  obtain ⟨t,before,app,ret,_⟩ := files.returned 1 j l lo hi call number edge
  exact ret.trans (reply.published t (Nat.le_trans (Nat.le_of_lt before) hi) app)

private theorem nonnegative (ok : code.msb = false) : code.toInt ≥ 0 := by
  rw [BitVec.toInt_eq_toNat_of_msb ok]
  exact Int.natCast_nonneg _

private theorem negative (bad : code.msb = true) : 2^63 ≤ code.toNat := by
  have neg : ¬code.msb = false := by rw [bad]; decide
  rw [BitVec.msb_eq_false_iff_two_mul_lt] at neg
  change ¬ 2 * code.toNat < 2^64 at neg
  omega

variable {op : FileOp}

theorem FileOp.reported (reply : FileReply r j stop code) (ok : op.valid e code) :
    Reported r j stop (op.attempt e code) := by
  intro t le app
  rw [reply.published t le app]
  constructor
  · unfold KernelRamfs.ResultAt FileOp.attempt
    cases sign : code.msb with
    | true => exact negative sign
    | false =>
      have small : code.toNat < 2^63 := by
        have lt : 2 * code.toNat < 2^64 := BitVec.msb_eq_false_iff_two_mul_lt.mp sign
        omega
      cases op with
      | opening => exact ok sign
      | writing offset => exact ⟨rfl,(ok.2 sign).2⟩
      | closing _ | mode => exact small
  · cases op <;> intro impossible <;> contradiction

theorem FileOp.receipt (reply : FileReply r j stop code) (ok : op.valid e code)
    (empty : Pipes.taken r k (j-k) .command = [])
    (args : ∀ amount, ToolIO.Arguments (r.state j) 1 (op.operation e amount) ∧
      OpenRecord r k j 1 (op.operation e amount)) :
    Receipt r k stop (j,1) (.setup i (op.attempt e code)) := by
  obtain ⟨physical,record⟩ := args (if code.msb then 0 else code.toNat)
  exact ⟨op.attempt e code,rfl,⟨rfl,empty,physical⟩,record,FileOp.reported reply ok⟩

theorem FileReply.opening (reply : FileReply r j (k+n) code) (two : OpenTwo r k n)
    (lo : k ≤ j) (hi : j < k+n) (call : Call large r.state 1 j)
    (nr4 : (r.state j).cpu.GPR[0] = 4) : FileOp.opening.valid e code := by
  intro sign
  rcases reply.source with eq | ⟨t,bound,app⟩
  · rw [eq] at sign
    exact ((by decide : ¬(-1 : BitVec 64).msb = false) sign).elim
  have same := reply.published t bound app
  rw [← same]
  exact two j lo hi call nr4 t bound app (by rw [same]; exact nonnegative sign)

theorem FileReply.writing (reply : FileReply r j (k+n) code) (cov : r.Covered (k+n))
    (files : ProcessView.Files.History large r.state k (k+n))
    (lo : k ≤ j) (call : Call large r.state 1 j)
    (args : ToolIO.Arguments (r.state j) 1 (.write 2 (e.file.data.drop off) 0))
    (pos : 0 < (e.file.data.drop off).length) :
    (FileOp.writing off).valid e code := by
  rcases reply.source with eq | ⟨t,bound,app⟩
  · rw [eq]
    exact ⟨by decide,fun bad => ((by decide : ¬(-1 : BitVec 64).msb = false) bad).elim⟩
  have same := reply.published t bound app
  have number := arguments_number args
  have op1 : (r.state j).cpu.GPR[0].toNat = 1 := args.1
  have len : (r.state j).cpu.GPR[2].toNat = (e.file.data.drop off).length := args.2.2.2.1
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have entered : Call pin r.state 1 j := by rw [pin_eq_pinned]; exact call
  rw [← same]
  refine ⟨Kernel.Proofs.Direct.ProcessFiles.writeNoRetry boot (cov.mono bound) entered op1 app,?_⟩
  intro sign
  have success := (files.applied 1 j t lo bound call number app).result.resolve_left
    (Int.not_lt.mpr (nonnegative sign))
  rw [ProcessView.Files.Success,op1] at success
  obtain ⟨_,_,_,_,_,_,limit,zero,_⟩ := success
  rw [len] at limit zero
  exact ⟨Nat.pos_of_ne_zero (fun eq => Nat.ne_of_gt pos (zero eq)),limit⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
