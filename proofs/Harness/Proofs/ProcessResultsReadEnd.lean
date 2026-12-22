import Harness.Proofs.ProcessResultsReadContext

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessResults.ReadFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open Controller (word natWord)
open ResultIO (formatted)

variable {s t : CPU} {a : Tools.Action} {xs : Bytes} {o : ResultIO.Observation}
variable {r : KernelRun} {k n pc : Nat} {e : ResultIO.Event}

structure Errors : Prop where
  denied : ∀ {a s}, Path a s → Binary.Site body1d87 s 0x1d9c →
    PartialReply s [] → gpr s 15 = 0 → (gpr s 0).toInt < 0 →
    ∃ t, Route s t ∧ Output s t (formatted a (.failed .openFile (gpr s 0).toInt))
  failed : ∀ {a s}, Path a s → Binary.Site body1d87 s 0x1dca → Descriptor s →
    ∃ t, Route s t ∧ Output s t (formatted a (.failed .read (gpr s 13).toInt))

structure Closing (a : Tools.Action) (s : CPU) (pc : Nat) (o : ResultIO.Observation) : Prop where
  trap : Request s pc
  finish : ∀ {r k n e u}, Resume r k n e s u pc →
    ∃ t, Route u t ∧ Output s t (formatted a o)

private theorem closeRequest {c : Region} (site : Binary.Site c s pc) (image : Loaded s.external)
    (addr : pc = 0x1dc8 ∨ pc = 0x1ee8) (nr : gpr s 0 = 5) : Request s pc := by
  refine ⟨site.ready,image,site.rip,?_,by rw [nr]; decide,?_,?_⟩
  · rcases addr with rfl | rfl <;> decide
  · rw [nr]
    intro bad
    exact False.elim ((by decide : ¬ ((5 : Word) = 0 ∨ (5 : Word) = 1)) bad)
  · intro i hit
    unfold destinations at hit
    rw [nr] at hit
    exact False.elim hit

theorem successful (site : Binary.Site body1e7f s 0x1eea) (path : Path a s)
    (buf : PartialReply s xs) (total : gpr s 8 = word xs.length) :
    ∃ t, Route s t ∧ Output s t (formatted a (.data xs false)) := by
  cases xs with
  | nil =>
    obtain ⟨t,endFile⟩ := emptyFile site buf path.room total
    exact ⟨t,endFile.trace.route,endFile.output path.space⟩
  | cons b rest =>
    have ne : gpr s 8 ≠ 0 := by
      have size := buf.bound
      intro eq
      have val := congrArg BitVec.toNat total
      rw [eq,natWord (by omega)] at val
      simp at val
    obtain ⟨t,endFile⟩ := nonemptyFile site buf (by simp) ne
    exact ⟨t,endFile.trace.route,endFile.output path.space⟩

theorem closing (h : ReadEnd s o) (path : Path a s) (nr : gpr s 0 = 5)
    (errors : Errors) : ∃ pc, Closing a s pc o := by
  cases h with
  | eof site buf total =>
    refine ⟨_,closeRequest site buf.image (.inr rfl) nr,?_⟩
    intro r k n e u ret
    obtain ⟨save,after,frame⟩ := quietReturn path ret (.inr nr)
    have out := buf.move (t := u) frame (by simp)
    have pos : Binary.Site body1e7f u 0x1eea := ⟨ret.ready,ret.ip,wide,out.image.code body1e7fFound⟩
    have count := (ret.kept 8 (by decide) (by decide) (by decide) (by decide)).trans total
    obtain ⟨t,route,result⟩ := successful pos after out count
    exact ⟨t,route,result.earlier save⟩
  | marked site buf nz =>
    refine ⟨_,closeRequest site buf.image (.inr rfl) nr,?_⟩
    intro r k n e u ret
    obtain ⟨save,after,frame⟩ := quietReturn path ret (.inr nr)
    have out := buf.move (t := u) frame (by simp)
    have pos : Binary.Site body1e7f u 0x1eea := ⟨ret.ready,ret.ip,wide,out.image.code body1e7fFound⟩
    have ne : gpr u 8 ≠ 0 := by rw [ret.kept 8 (by decide) (by decide) (by decide) (by decide)]; exact nz
    have len : (literal "\n[... truncated]").length = 16 := by decide
    obtain ⟨t,done⟩ := nonemptyFile pos out (by rw [List.length_append,len]; omega) ne
    exact ⟨t,done.trace.route,(done.output after.space).earlier save⟩
  | failed site buf status =>
    refine ⟨_,closeRequest site buf.image (.inl rfl) nr,?_⟩
    intro r k n e u ret
    obtain ⟨save,after,frame⟩ := quietReturn path ret (.inr nr)
    have out := buf.move (t := u) frame (by simp)
    have pos : Binary.Site body1d87 u 0x1dca := ⟨ret.ready,ret.ip,wide,out.image.code body1d87Found⟩
    obtain ⟨t,route,result⟩ := errors.failed after pos out
    rw [ret.kept 13 (by decide) (by decide) (by decide) (by decide),status] at result
    exact ⟨t,route,result.earlier save⟩

end JobChannel.HTTPS.Agent.ProcessResults.ReadFile
