import Harness.Proofs.Transfer.Branch
import Harness.Proofs.Transfer.Moves
import Harness.Proofs.Transfer.Compare
import Harness.Proofs.Transfer.Segment
import Harness.Spec.Channel.Harness.Isolation

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {p : Pipe} {a : Word} {b : Bytes}

def sysOff (p : Pipe) : Nat := if p.writes then 0x6d else 0x22
def nr (p : Pipe) : Nat := if p.writes then 1 else 0

structure Trap (p : Pipe) (s : X86.State σ) (a : Word) (b : Bytes) : Prop where
  here : Here s (sysOff p)
  regs : Regs p s a b.length
  size : b.length < 2^32
  live : b ≠ []
  number : gpr s 0 = BitVec.ofNat 64 (nr p)
  amount : gpr s 2 = BitVec.ofNat 64 (count b)

theorem Trap.opcode (h : Trap p s a b) :
    CodeIn (codeRange s.RIP [0x0f,0x05]) s := by
  rw [h.here.ip]
  exact h.here.part _ (by cases p <;> rfl)

theorem Trap.allowed (h : Trap p s a b) :
    Isolation.gate 2 (gpr s 0).toNat (gpr s 7).toNat (gpr s 2).toNat = true := by
  obtain ⟨pos,upper,_⟩ := count_bounds h.live
  rw [h.number,h.amount,h.regs.fd,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (show nr p < 2^64 by cases p <;> decide),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show p.fd < 2^64 by cases p <;> decide),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show count b < 2^64 by omega), Isolation.core_abi]
  exact Or.inr ⟨pos,upper,by cases p <;> decide⟩

variable [DataModel σ]

theorem done (h : Here s 0x4d) (r : Regs p s a 0) :
    ∃ t, Segment s t 2 0x77 [] ∧ gpr t 10 = 0 := by
  obtain ⟨u,eu,flag⟩ := testEmpty h
  obtain ⟨t,et⟩ := branchOnEmpty eu.atNext
  rw [flag,r.left32,ite_eq_left (by decide)] at et
  exact ⟨t,eu.seg.append et.seg,(et.keep 10).trans ((eu.keep 10).trans r.zero)⟩

private theorem cap (h : Here s 0x4d) (r : Regs p s a b.length)
    (size : b.length < 2^32) (live : b ≠ []) :
    ∃ t, Segment s t 5 0x62 [2] ∧ gpr t 2 = BitVec.ofNat 64 (count b) := by
  obtain ⟨u,eu,flag⟩ := testEmpty h
  obtain ⟨v,ev⟩ := branchOnEmpty eu.atNext
  have notzero : (BitVec.ofNat 32 b.length == 0) ≠ true := by
    intro e
    have z := congrArg BitVec.toNat (beq_iff_eq.mp e)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt size] at z
    exact live (List.length_eq_zero_iff.mp z)
  rw [flag,r.left32,ite_eq_right notzero] at ev
  obtain ⟨x,ex,below⟩ := testChunk ev.atNext
  obtain ⟨y,ey,flags⟩ := maximum ex.atNext
  obtain ⟨t,et⟩ := capCount ey.atNext
  have f := (((eu.seg.append ev.seg).append ex.seg).append ey.seg)
  have v8 := (f.frame.dword 8 (by decide)).trans r.left32
  have u8 := (((eu.seg.append ev.seg).frame).dword 8 (by decide)).trans r.left32
  refine ⟨t,(f.append et.seg).frame_as (by decide),?_⟩
  rw [et.val,cond,condHolds_2,flags,below,u8,BitVec.toNat_ofNat,Nat.mod_eq_of_lt size,
    v8,show dword y 2 = 4096 from congrArg (BitVec.setWidth 32) ey.val]
  simp only [decide_eq_true_eq]
  unfold count chunkMax
  split
  · next lt => rw [Nat.min_eq_left (by omega),wide32 size]
  · next ge => rw [Nat.min_eq_right (by omega)]; rfl

theorem ask (h : Here s 0x4d) (r : Regs p s a b.length)
    (size : b.length < 2^32) (live : b ≠ []) :
    ∃ t, Segment s t 8 (sysOff p) [0,2] ∧ Trap p t a b := by
  obtain ⟨u,eu,c⟩ := cap h r size live
  obtain ⟨v,ev,choice⟩ := testRead eu.dest
  obtain ⟨w,ew⟩ := branchOnRead ev.atNext
  rw [(eu.frame.dword 9 (by decide)).trans r.mode] at choice
  rw [choice] at ew
  have amount := (ew.keep 2).trans ((ev.keep 2).trans c)
  have f := (eu.append ev.seg).append ew.seg
  cases dir : p.writes
  · rw [dir,ite_eq_left (by decide)] at ew
    obtain ⟨t,et⟩ := startRead ew.atNext
    rw [dir,ite_eq_left (by decide)] at f
    have path : Segment s t 8 (sysOff p) [0,2] := by
      rw [sysOff,dir,ite_eq_right (by decide)]
      exact (f.append et.seg).frame_as (by decide)
    refine ⟨t,path,path.dest,r.keep (path.frame_as (by decide)).frame,size,live,?_,
      (et.keep 2 (by decide)).trans amount⟩
    rw [et.val,BitVec.xor_self,nr,dir]; rfl
  · rw [dir,ite_eq_right (by decide)] at ew
    obtain ⟨t,et⟩ := startWrite ew.atNext
    rw [dir,ite_eq_right (by decide)] at f
    have path : Segment s t 8 (sysOff p) [0,2] := by
      rw [sysOff,dir,ite_eq_left (by decide)]
      exact (f.append et.seg).frame_as (by decide)
    refine ⟨t,path,path.dest,r.keep (path.frame_as (by decide)).frame,size,live,?_,
      (et.keep 2 (by decide)).trans amount⟩
    rw [et.val,nr,dir]; rfl

end JobChannel.CoreTransfer
