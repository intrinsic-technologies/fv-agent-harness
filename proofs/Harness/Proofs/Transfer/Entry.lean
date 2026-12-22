import Harness.Proofs.Transfer.Frame
import Harness.Proofs.Transfer.Resume

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable [DataModel σ] [StackModel σ]
variable {p : Pipe} {a : Word} {b : Bytes}

structure Inputs (p : Pipe) (s : X86.State σ) (a : Word) (b : Bytes) : Prop where
  fd : dword s 7 = BitVec.ofNat 32 p.fd
  buf : gpr s 6 = a
  length : dword s 2 = BitVec.ofNat 32 b.length
  small : b.length < 2^32

theorem prepare (h : Here s 1) (args : Inputs p s a b) :
    ∃ t, Segment s t 7 0x4d (5 :: Scratch) ∧ Regs p t a b.length := by
  obtain ⟨j,ej⟩ := setBP h
  obtain ⟨k,ek⟩ := remaining ej.atNext
  obtain ⟨l,el⟩ := saveFd ek.atNext
  obtain ⟨m,em⟩ := cleanFd el.atNext
  obtain ⟨n,en⟩ := direction em.atNext
  obtain ⟨q,eq⟩ := reset en.atNext
  obtain ⟨t,et⟩ := enterLoop eq.atNext
  have f := ((((ej.seg.append ek.seg).append el.seg).append em.seg).append en.seg)
  have fd := ((ej.seg.append ek.seg).frame.dword 7 (by decide)).trans args.fd
  have mode : dword m 9 = BitVec.ofNat 32 p.fd := by
    rw [dword,em.keep 9 (by decide),el.val,fd,low32]
  have fd' := (el.seg.frame.dword 7 (by decide)).trans fd
  have path := (f.append eq.seg).append et.seg
  refine ⟨t,path.frame_as (by decide),?_,(path.frame 6 (by decide)).trans args.buf,?_,?_,?_⟩
  · rw [et.keep,eq.keep 7 (by decide),en.keep 7 (by decide),em.val,fd',wide32
      (by cases p <;> decide)]
  · have post := ((((el.seg.append em.seg).append en.seg).append eq.seg).append et.seg)
    rw [post.frame.dword 8 (by decide),dword,ek.val,low32,ej.seg.frame.dword 2 (by decide),
      args.length]
  · rw [dword,et.keep,eq.keep 9 (by decide),en.val,low32,mode]
    cases p <;> rfl
  · rw [et.keep,eq.val,BitVec.xor_self]; rfl

theorem enter (h : Here s 0) (room : StackSpace s) (args : Inputs p s a b) :
    ∃ t, Path s t 8 ∧ Here t 0x4d ∧ Frame s t ∧ Regs p t a b.length ∧
      t.external = memStore s.external (pushAddr s) (gpr s 5) := by
  obtain ⟨u,step,here,f,keep,m⟩ := spill h room
  have after : Inputs p u a b :=
    ⟨(keep.dword 7 (by decide)).trans args.fd,(keep 6 (by decide)).trans args.buf,
      (keep.dword 2 (by decide)).trans args.length,args.small⟩
  obtain ⟨t,path,r⟩ := prepare here after
  exact ⟨t,.cons step path.steps,path.dest,f.next path (by decide),r,path.mem.trans m⟩

end JobChannel.CoreTransfer
