import Harness.Proofs.ProcessWorkRunPair

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.HTTPS.Agent.ProcessResults.Run (Parent)
open JobChannel.Harness Harness.Spec.Headline
open ToolsShared ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u v w : CPU} {a : Tools.Action} {f : Frame} {i j : Nat}

theorem nonnegative {x : Word} (ok : 0 ≤ x.toInt) : x.msb = false := by
  have bound := x.isLt
  apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
  rw [BitVec.toInt_eq_toNat_cond] at ok
  split at ok <;> omega

theorem negative {x : Word} (bad : x.toInt < 0) : x.msb = true := by
  cases eq : x.msb with
  | true => rfl
  | false => rw [BitVec.toInt_eq_toNat_of_msb eq] at bad; omega

private theorem site (p : Parent a s t i) : Binary.Site body1c35 t i :=
  ⟨p.ready,p.ip,ToolsShared.wide,p.buf.image.code body1c35Found⟩

private theorem request (p : Parent a s t i) (pc : i ∈ [0x1c56,0x1c6d,0x1ff2])
    (nr : gpr t 0 = 22 ∨ gpr t 0 = 5) : Request t i := by
  refine ⟨p.ready,p.buf.image,p.ip,?_,?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
    rcases pc with rfl|rfl|rfl <;> decide
  · rcases nr with h|h <;> rw [h] <;> decide
  · intro cond
    rcases nr with h|h <;> rw [h] at cond <;> exact absurd cond (by decide)
  · intro _ ch
    rcases nr with h|h <;> rw [destinations,h] at ch <;> exact False.elim ch

private theorem through {c : Region} (entry : Entry s f a)
    (p : Parent a s t i) (d : Descriptors t) (path : ToolsTrace.Cursor c t u j)
    (sp : gpr u 4 = gpr t 4) (bp : gpr u 5 = gpr t 5) :
    Parent a s u j ∧ Descriptors u :=
  ⟨move entry p path.ready path.rip (kept path.mem) sp bp,d.move (kept path.mem) bp⟩

theorem toFork (entry : Entry s f a) (p : Parent a s t 0x1c48) (d : Descriptors t)
    (ok : 0 ≤ (gpr t 0).toInt) :
    ∃ u, Guard t u ∧ Parent a s u 0x1c56 ∧ Descriptors u ∧ Request u 0x1c56 ∧
      gpr u 0 = 22 := by
  obtain ⟨x,test,same⟩ := Fork.pipeResult (site p)
  rw [nonnegative ok] at test
  obtain ⟨u,go,num,sp,bp⟩ := Fork.forkArgs test.toSite
  have path := test.join go
  obtain ⟨parent,ds⟩ := through entry p d path (by rw [sp,same]) (by rw [bp,same])
  exact ⟨u,guarded path.route,parent,ds,request parent (by decide) (.inl num),num⟩

theorem toShut (entry : Entry s f a) (p : Parent a s t 0x1c58) (d : Descriptors t)
    (ne : gpr t 0 ≠ 0) :
    ∃ u, Guard t u ∧ Parent a s u 0x1c6d ∧ Descriptors u ∧ Request u 0x1c6d ∧
      gpr u 0 = 5 ∧ gpr u 7 = 3 ∧ gpr u 14 = gpr t 0 := by
  obtain ⟨x,test,same⟩ := Fork.forkResult (site p)
  have forked : (gpr t 0 == 0) = false :=
    Bool.eq_false_iff.mpr (fun eq => ne (beq_iff_eq.mp eq))
  rw [forked] at test
  obtain ⟨y,save,pid,sp,bp⟩ := Fork.savePid test.toSite
  have path := test.join save
  obtain ⟨saved,ds⟩ := through entry p d path (by rw [sp,same]) (by rw [bp,same])
  obtain ⟨u,go,num,fd,sp',bp',id⟩ := Fork.parentCloseWrite save.toSite
    (saved.buf.image.read ds.writeArea)
  obtain ⟨parent,ds'⟩ := through entry saved ds go sp' bp'
  refine ⟨u,guarded (path.join go).route,parent,ds',request parent (by decide) (.inr num),
    num,?_,by rw [id,pid,same]⟩
  rw [fd,ds.writer]
  rfl

theorem toPump (entry : Entry s f a) (p : Parent a s t 0x1c6f) (d : Descriptors t)
    (ok : 0 ≤ (gpr t 14).toInt) :
    ∃ u, Guard t u ∧ Parent a s u 0x1c78 ∧ Descriptors u ∧ gpr u 14 = gpr t 14 := by
  obtain ⟨u,test,same⟩ := Fork.forkFailure (site p)
  rw [nonnegative ok] at test
  obtain ⟨parent,ds⟩ := through entry p d test (by rw [same]) (by rw [same])
  exact ⟨u,guarded test.route,parent,ds,by rw [same]⟩

theorem toClose (entry : Entry s f a) (p : Parent a s t 0x1c6f) (d : Descriptors t)
    (bad : (gpr t 14).toInt < 0) :
    ∃ u, Guard t u ∧ Parent a s u 0x1ff2 ∧ Descriptors u ∧ Request u 0x1ff2 ∧
      gpr u 0 = 5 ∧ gpr u 7 = 2 ∧ gpr u 14 = gpr t 14 := by
  obtain ⟨x,test,same⟩ := Fork.forkFailure (site p)
  rw [negative bad] at test
  obtain ⟨failed,ds⟩ := through entry p d test (by rw [same]) (by rw [same])
  have block : Binary.Site body1e7f x 0x1fe9 :=
    ⟨test.ready,test.rip,ToolsShared.wide,failed.buf.image.code body1e7fFound⟩
  obtain ⟨u,go,num,fd,sp,bp,id⟩ := Fork.forkErrorClose block (failed.buf.image.read ds.readArea)
  obtain ⟨parent,ds'⟩ := through entry failed ds go sp bp
  refine ⟨u,(guarded test.route).join (guarded go.route),parent,ds',
    request parent (by decide) (.inr num),num,?_,by rw [id,same]⟩
  rw [fd,ds.reader]
  rfl

end Harness.Proofs.ProcessWorkRun
