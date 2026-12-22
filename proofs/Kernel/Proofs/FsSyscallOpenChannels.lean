import Kernel.Proofs.FsSyscallOpenPlanBody
import Kernel.Proofs.SysCallDup2Channels

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe (openFile slotNumber)
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes Metadata SameChannels Channels Owners
  number fileKind object fd_low slot_read file_read KeepsPipe SkipsExec active_refs
  channels_of_rights file_nat pipe_nat)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (file_index file_fields)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "lm" => Direct.FsRun.lm

variable {w : InitialWorld} {m m' n n' : Ram} {p : Fin 16} {P : Addr → Prop}

theorem fdNat (i : Fin 16) (d : Fin 32) :
    (fdAddr lm i d).toNat = 0x20d210 + 912*i.val + 776 + 4*d.val :=
  FsRecovery.descriptor_nat i d

def ChanBytes (q : Addr) : Prop := TableBytes q ∧ ¬ Metadata q

def MadeKeep (p : Fin 16) (d : Fin 32) (k : Nat) (q : Addr) : Prop :=
  ChanBytes q ∧ ¬ Window (0x20d210 + 912*p.val + 776 + 4*d.val) 4 q ∧
    ¬ Window (0x211d60 + 24*k) 12 q

structure OpenMade (p : Fin 16) (d : Fin 32) (k : Fin 128) (m n : Ram) : Prop where
  frame : Frame (MadeKeep p d k.val) m n
  free : (openFile m k).refs = 0
  slot : slotNumber n p d = k.val + 1
  kind : (openFile n k).kind ≠ 3 ∧ (openFile n k).kind ≠ 4
  fresh : slotNumber m p d = 0
  unmarked : ¬ Direct.FsRun.marked (ramReadU32 n (fdAddr lm p d))

def OpenChan (p : Fin 16) (m n : Ram) : Prop :=
  Frame ChanBytes m n ∨ ∃ d k, OpenMade p d k m n

theorem chanFd (i : Fin 16) (d : Fin 32) : Inside ChanBytes (fdAddr lm i d) 4 := by
  have t := TableBytes.fd i d
  have e := fdNat i d
  have hi := i.isLt
  have hd := d.isLt
  refine ⟨t.1,t.2.1,fun q l u => ⟨t.2.2 q l u,?_⟩⟩
  unfold Metadata Window
  omega

theorem chanFile (j : Fin 128) : Inside ChanBytes (openFileAddr lm j.val) 12 := by
  have t := TableBytes.file j
  have e := file_nat j.isLt
  have hj := j.isLt
  refine ⟨t.1,t.2.1,fun q l u => ⟨t.2.2 q l u,?_⟩⟩
  unfold Metadata Window
  omega

theorem chanPipe (q : Fin 16) : Inside ChanBytes (pipeAddr lm q.val) 20 := by
  have t := TableBytes.pipe q
  have e := pipe_nat q.isLt
  have hq := q.isLt
  refine ⟨t.1,t.2.1,fun r l u => ⟨t.2.2 r l u,?_⟩⟩
  unfold Metadata Window
  omega

theorem chanSame (f : Frame ChanBytes m n) : SameChannels m n := by
  constructor
  · exact fun i d => (LoaderSpan.word32 f _ (chanFd i d).byte).symm
  · exact fun j => (LoaderSpan.word32 f _ fun l hl => (chanFile j).byte l (by omega)).symm
  · exact fun j => (LoaderSpan.word32 f _ ((chanFile j).sub 4 4 (by decide)).byte).symm
  · exact fun j => (LoaderSpan.word32 f _ ((chanFile j).sub 8 4 (by decide)).byte).symm
  · intro q
    have area := chanPipe ⟨q.val,by omega⟩
    exact (LoaderSpan.word32 f _ fun l hl => area.byte l (by omega)).symm

theorem rowKept (f : Frame P m n) (j : Fin 128)
    (hP : ∀ q : Addr, 0x211d60 + 24*j.val ≤ q.toNat → q.toNat < 0x211d60 + 24*j.val + 12 → P q) :
    openFile n j = openFile m j := by
  have e := file_nat j.isLt
  have hj := j.isLt
  have area : Inside P (openFileAddr lm j.val) 12 :=
    ⟨by omega,by omega,fun q l u => hP q (by omega) (by omega)⟩
  rw [file_read,file_read]
  congr 1
  · have word := area.sub 0 4 (by decide)
    rw [show openFileAddr lm j.val + BitVec.ofNat 64 0 = openFileAddr lm j.val from
      BitVec.add_zero _] at word
    exact congrArg BitVec.toNat (f.load (n := 32) word)
  · exact congrArg BitVec.toNat (f.load (n := 32) (area.sub 4 4 (by decide)))
  · exact congrArg BitVec.toNat (f.load (n := 32) (area.sub 8 4 (by decide)))

theorem slotKeptN (f : Frame P m n) (d : Fin 32)
    (hP : ∀ q : Addr, 0x20d210 + 912*p.val + 776 + 4*d.val ≤ q.toNat →
      q.toNat < 0x20d210 + 912*p.val + 776 + 4*d.val + 2 → P q) :
    slotNumber n p d = slotNumber m p d := by
  have e := fdNat p d
  have hp := p.isLt
  have hd := d.isLt
  rw [Kernel.Proofs.KernelObjects.FdPipe.Linked.slotNumber_eq,Kernel.Proofs.KernelObjects.FdPipe.Linked.slotNumber_eq,
    Direct.FsRun.linked_slot]
  exact congrArg BitVec.toNat (f.load ⟨by omega,by omega,fun q l u => hP q (by omega) (by omega)⟩)

theorem rowChan (j : Fin 128) (q : Addr) (lo : 0x211d60 + 24*j.val ≤ q.toNat)
    (hi : q.toNat < 0x211d60 + 24*j.val + 12) : ChanBytes q := by
  have e := file_nat j.isLt
  exact (chanFile j).2.2 q (by omega) (by omega)

theorem slotChan (d : Fin 32) (q : Addr) (lo : 0x20d210 + 912*p.val + 776 + 4*d.val ≤ q.toNat)
    (hi : q.toNat < 0x20d210 + 912*p.val + 776 + 4*d.val + 2) : ChanBytes q := by
  have e := fdNat p d
  exact (chanFd p d).2.2 q (by omega) (by omega)

theorem OpenChan.pre (f : Frame ChanBytes m m') (h : OpenChan p m' n) : OpenChan p m n := by
  rcases h with g | ⟨d,k,mk⟩
  · exact .inl (f.trans g)
  · refine .inr ⟨d,k,⟨(f.mono fun _ hq => hq.1).trans mk.frame,?_,mk.slot,mk.kind,?_,mk.unmarked⟩⟩
    · rw [← rowKept f k (rowChan k)]
      exact mk.free
    · rw [← slotKeptN f d (slotChan d)]
      exact mk.fresh

theorem OpenChan.post (h : OpenChan p m n') (f : Frame ChanBytes n' n) : OpenChan p m n := by
  rcases h with g | ⟨d,k,mk⟩
  · exact .inl (g.trans f)
  · refine .inr ⟨d,k,⟨mk.frame.trans (f.mono fun _ hq => hq.1),mk.free,?_,?_,mk.fresh,?_⟩⟩
    · rw [slotKeptN f d (slotChan d)]
      exact mk.slot
    · rw [rowKept f k (rowChan k)]
      exact mk.kind
    · rw [← (chanSame f).fd p d]
      exact mk.unmarked

section
variable {t : TraceStates} {k l : Nat} {owner : Owners}

theorem openChannels (made : OpenChan p (t k).cpu.external (t l).cpu.external)
    (rtk : RuntimeTables w (t k).cpu.external) (rt : RuntimeTables w (t l).cpu.external)
    (ch : Channels t k owner) (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (skip : ∀ q, SkipsExec t k l q) (keep : ∀ r, bootPipe lm t k r → KeepsPipe t k l r)
    (prior : ∀ q, live lm (t l) q → live lm (t k) q)
    (identity : ∀ q, live lm (t l) q → original lm t k q → original lm t l q) :
    Channels t l owner := by
  rcases made with same | ⟨d,j0,mk⟩
  · exact ch.frame_span seen le skip keep (chanSame same) prior identity
  apply channels_of_rights rt.balanced
  · intro q f
    have bound := rt.files.slots q f
    rw [slot_read] at bound
    exact bound
  intro q f alive
  dsimp only
  intro nz pipe
  by_cases e : q = p ∧ f = d
  · obtain ⟨e1,e2⟩ := e
    subst e1
    subst e2
    have num : number (t l).cpu.external q f = j0.val + 1 := (slot_read _ q f).symm.trans mk.slot
    have fk := (file_fields (t l).cpu.external j0 num).1
    rw [← fk] at pipe
    rcases pipe with h | h
    · exact absurd h mk.kind.1
    · exact absurd h mk.kind.2
  have ne : q.val ≠ p.val ∨ f.val ≠ d.val := by
    by_cases a : q = p
    · exact .inr fun b => e ⟨a,Fin.ext b⟩
    · exact .inl fun b => a (Fin.ext b)
  have hw : ramReadU32 (t l).cpu.external (fdAddr lm q f) =
      ramReadU32 (t k).cpu.external (fdAddr lm q f) := by
    apply LoaderSpan.word32 mk.frame
    intro r hr
    have ad := fdNat q f
    have hq := q.isLt
    have hf := f.isLt
    have s := addr_sum (fdAddr lm q f) r (by omega)
    have inside := (chanFd q f).2.2 (fdAddr lm q f + BitVec.ofNat 64 r) (by omega) (by omega)
    unfold MadeKeep
    refine ⟨inside,?_,?_⟩
    · unfold Window
      omega
    · unfold Window
      omega
  have numEq : number (t k).cpu.external q f = number (t l).cpu.external q f := by
    unfold number
    rw [fd_low,fd_low,hw]
  have nzk : number (t k).cpu.external q f ≠ 0 := by rw [numEq]; exact nz
  obtain ⟨j,idx⟩ := file_index rtk nzk
  have idxL : number (t l).cpu.external q f = j.val + 1 := by rw [← numEq]; exact idx
  have live := active_refs rtk.balanced (i := q) (fd := f) (j := j) (by rw [slot_read]; exact idx)
  have jk : j ≠ j0 := by
    rintro rfl
    exact live mk.free
  have row : openFile (t l).cpu.external j = openFile (t k).cpu.external j := by
    refine rowKept mk.frame j ?_
    intro r lo hi
    unfold MadeKeep
    refine ⟨rowChan j r lo hi,?_,?_⟩
    · have ad := fdNat p d
      have hp := p.isLt
      have hd := d.isLt
      have hj := j.isLt
      unfold Window
      omega
    · have hj := j.isLt
      have hj0 := j0.isLt
      have jne : j.val ≠ j0.val := fun b => jk (Fin.ext b)
      unfold Window
      omega
  have fkK := file_fields (t k).cpu.external j idx
  have fkL := file_fields (t l).cpu.external j idxL
  have kindEq : fileKind (t k).cpu.external (number (t k).cpu.external q f) =
      fileKind (t l).cpu.external (number (t l).cpu.external q f) := by
    rw [← fkK.1,← fkL.1,row]
  have objEq : object (t k).cpu.external (number (t k).cpu.external q f) =
      object (t l).cpu.external (number (t l).cpu.external q f) := by
    rw [← fkK.2,← fkL.2,row]
  have pipeK : fileKind (t k).cpu.external (number (t k).cpu.external q f) = 3 ∨
      fileKind (t k).cpu.external (number (t k).cpu.external q f) = 4 := by
    rw [kindEq]; exact pipe
  have r := (ch.right (prior q alive) rfl nzk rfl rfl pipeK).retain seen le (skip q) (keep _)
    (identity q alive)
  rw [kindEq,objEq,numEq,← hw] at r
  exact r
end

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
