import Harness.Proofs.ProcessWorkRunPipe
import Harness.Proofs.Broker.Decode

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
open JobChannel (le32)
open ToolsShared ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {s t u v w : CPU} {a : Tools.Action} {f : Frame} {r : KernelRun}
  {k n i j : Nat} {e : ResultIO.Event} {row : ResultIO.Row}

structure Descriptors (s : CPU) : Prop where
  readArea : Area (gpr s 5 + (-48#64)) 4
  writeArea : Area (gpr s 5 + (-44#64)) 4
  reader : memLoad s.external (gpr s 5 + (-48#64)) 32 = 2
  writer : memLoad s.external (gpr s 5 + (-44#64)) 32 = 3

theorem AtPipe.arguments (h : AtPipe s t) (reply : Resume r k n e t w 0x225d) :
    e.nr r = 27 ∧ e.fd r = (pair s).toNat ∧ e.buf r = 0 := by
  have here := reply.before
  have ptr : (r.state e.issue).cpu.GPR[7] = gpr t 7 := (here.equal.regs.gpr 7).symm
  have flags : (r.state e.issue).cpu.GPR[6] = gpr t 6 := (here.equal.regs.gpr 6).symm
  rw [ResultIO.Event.nr,ResultIO.Event.fd,ResultIO.Event.buf,here.rax,h.number,ptr,h.dest,
    flags,h.flags]
  exact ⟨rfl,rfl,rfl⟩

theorem AtPipe.descriptors (h : AtPipe s t) (entry : Entry s f a)
    (reply : Resume r k n e t w 0x225d) (created : ResultIO.Created r e row)
    (after : Parent a s u 0x1c48) (mem : u.external = w.external) :
    Descriptors u := by
  have loc := pair_addr entry.space
  have low := entry.space.1
  have hi := entry.space.2
  have area : Area (pair s) 8 := .inr (by omega)
  have raw := created.2.1
  rw [(h.arguments reply).2.1] at raw
  have resident : Resident w.external (pair s) (le32 2 ++ le32 3) :=
    (ProcessTools.buffer_iff (bs := le32 2 ++ le32 3) reply.after reply.maps area).mpr raw
  have first : gpr u 5 + (-48#64) = pair s := by rw [pair_bp after.bp,pair,after.sp]; rfl
  have second : gpr u 5 + (-44#64) = bump (pair s) 4 := by
    rw [after.bp,after.sp,pair,bump,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have loc' := bump_nat (pair s) 4 (by omega)
  refine ⟨by rw [first]; exact .inr (by omega),by rw [second]; exact .inr (by omega),?_,?_⟩
  · rw [mem,first]
    exact BitVec.eq_of_toNat_eq (resident32 (x := 2) (y := 0) (z := 0) (w := 0)
      (xs := []) resident.head)
  · rw [mem,second]
    exact BitVec.eq_of_toNat_eq (resident32 (a := bump (pair s) 4)
      (x := 3) (y := 0) (z := 0) (w := 0) (xs := []) resident.tail)

abbrev Preserved (s t : CPU) := Changed s.external t.external (fun _ => False)

theorem kept (mem : t.external = s.external) : Preserved s t := by
  unfold Preserved
  rw [mem]
  exact .refl

theorem Descriptors.move (d : Descriptors s) (mem : Preserved s t)
    (bp : gpr t 5 = gpr s 5) : Descriptors t := by
  have same (x : Word) (n : Nat) : memLoad t.external x n = memLoad s.external x n := by
    apply memLoad_congr
    intro i _
    unfold memByte
    rw [mem.keep _ (fun h => h)]
  refine ⟨by rw [bp]; exact d.readArea,by rw [bp]; exact d.writeArea,?_,?_⟩
  · rw [bp]
    exact (same (gpr s 5 + (-48#64)) 32).trans d.reader
  · rw [bp]
    exact (same (gpr s 5 + (-44#64)) 32).trans d.writer

theorem move (entry : Entry s f a) (parent : Parent a s t i)
    (ready : ReadyToStep u) (ip : u.RIP = pcAt j) (mem : Preserved t u)
    (sp : stackPtr u = stackPtr t) (bp : gpr u 5 = gpr t 5) : Parent a s u j := by
  have valid := (Tools.prepare_safe entry.prepared).first.2.1
  have size : (ToolsArgs.outputs a).first.length ≤ 256 := by
    change (a.first.bytes ++ [0]).length ≤ 256
    rw [List.length_append,List.length_singleton]
    omega
  have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have slots := parent.toSavedSlots.trans
    (SavedSlots.ofChange (parent.toSavedSlots.room entry.space) sp mem (by simp))
  exact ⟨slots,ready,ip,parent.buf.move mem (by simp),by rw [bp,parent.bp,sp],
    mem.bytes parent.path (by omega) (by simp)⟩

theorem advance (entry : Entry s f a) (parent : Parent a s t i) (d : Descriptors t)
    (reply : Resume r k n e t u i) (num : gpr t 0 = 5 ∨ gpr t 0 = 22) :
    Parent a s u (i+2) ∧ Descriptors u ∧ gpr u 14 = gpr t 14 := by
  have mem : Preserved t u := by
    have delta := reply.frame
    unfold destinations at delta
    rcases num with eq|eq <;> rw [eq] at delta <;> exact delta
  have sp : stackPtr u = stackPtr t := reply.kept 4 (by decide) (by decide) (by decide) (by decide)
  have bp := reply.kept 5 (by decide) (by decide) (by decide) (by decide)
  exact ⟨move entry parent reply.ready reply.ip mem sp bp,d.move mem bp,
    reply.kept 14 (by decide) (by decide) (by decide) (by decide)⟩

end Harness.Proofs.ProcessWorkRun
