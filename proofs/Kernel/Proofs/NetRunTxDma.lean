import Kernel.Proofs.NetRunTxControl
import Kernel.Proofs.SlotModelNetRun
import Kernel.Proofs.HighCertPublic

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Layout

variable {p : Nat} {x y z : View} {m : Ram} {a : Addr} {w : InitialWorld}

def DescriptorByte (p : Nat) (a : Addr) := Window (Tx.descriptorAtRank p).toNat 16 a

abbrev Log (p : Nat) (a : Addr) (_ : UInt8) := DescriptorByte p a

abbrev Sequence (w : InitialWorld) (p : Nat) :=
  HighCert.PublicTrack w DmaRun.InputByte (Log p)

theorem DescriptorByte.input (h : DescriptorByte p a) : DmaRun.InputByte a :=
  DmaRun.descriptor_input (j := p) ⟨h.1,h.2⟩

theorem inputDma (h : DmaRun.InputByte a) : Direct.FlowCert.Dma a := by
  change 0x1600000 ≤ a.toNat ∧ a.toNat < 0x1a00000
  unfold DmaRun.InputByte at h
  omega

theorem protects (hw : valid w) (p : Nat) : HighCert.Protects w (Log p) := by
  intro q _ hp fix
  exact fixed_disjoint hw q fix (.inl (inputDma (DescriptorByte.input hp)))

theorem inside (p : Nat) : Inside (DescriptorByte p) (Tx.descriptorAtRank p) 16 := by
  have h := Direct.EgressRun.descriptor_inside p
  exact ⟨h.1,h.2.1,fun _ lo hi => ⟨lo,hi⟩⟩

theorem firstWord (p : Nat) : Inside (DescriptorByte p) (Tx.descriptorAtRank p) 4 := by
  obtain ⟨hi,lo,within⟩ := inside p
  exact ⟨by omega,lo,fun q l r => within q l (by omega)⟩

theorem logged (g : Inside (DescriptorByte p) a 4) (v : BitVec 32) :
    HighCert.Journal (Log p) (.store a v) := by
  intro q byte hit _
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a q v byte).mp hit
  exact g.byte j hj

theorem inputFrame (m : Ram) (v : BitVec 32) (g : Inside (DescriptorByte p) a 4) :
    Frame Inputs m (memStore m a v) := by
  have bound := g.1
  refine Frame.afterWrite m a v (.refl _) (by omega) ?_
  intro q hp lo hi
  have dma := (inputDma (g.2.2 q lo hi).input).bounds
  rcases Direct.HighCert.Support.inputs (fun _ => False) hp with low | high
  · exact low.2 dma
  · omega

theorem Caller.afterStore (h : Caller x y) (regs : z.regs = y.regs)
    (fr : Frame Inputs y.ram z.ram) : Caller x z := by
  refine h.frame (by rw [regs]) (by rw [regs]) (by rw [regs]) (fr.mono ?_)
  intro q hp
  apply Workspace.input
  exact .inr (.inl (by unfold Window at hp; omega))

theorem storeWord {pc next : Addr} {d v : BitVec 32} {n : Nat} {Q : View → Prop}
    (off : Nat) (site : FlowCert.DmaSite pc (Direct.NetRun.dmaImm32 (.base 0 (.d32 d)) v))
    (ptr : 0x1604000#64 + y.regs[0] = Tx.descriptorAtRank p)
    (disp : d.signExtend 64 = 0x1604000#64 + bump off) (fit : off + 4 ≤ 16)
    (succ : pc + 10 = next) (ip : y.pc = pc)
    (cont : Sequence w p n ⟨next,y.regs,y.flags,
      memStore y.ram (Tx.descriptorAtRank p + bump off) v⟩ Q) :
    Sequence w p (n+1) y Q := by
  have addr : y.regs[0] + d.signExtend 64 = Tx.descriptorAtRank p + bump off := by
    rw [disp,← BitVec.add_assoc,BitVec.add_comm y.regs[0],ptr]
  have g := (inside p).sub off 4 fit
  refine HighCert.PublicTrack.dma site ip ?_ ?_ fun _ => ?_
  · change Inside Direct.FlowCert.Dma (y.regs[0]+d.signExtend 64) 4
    rw [addr]
    exact g.mono fun _ h => inputDma h.input
  · intro sample
    change HighCert.Journal (Log p) (.store (y.regs[0]+d.signExtend 64) (v.signExtend 32))
    rw [addr]
    exact logged g _
  · change Sequence w p n ⟨y.pc+10,y.regs,y.flags,
      memStore y.ram (y.regs[0]+d.signExtend 64) (v.signExtend 32)⟩ Q
    rw [ip,succ,addr,show v.signExtend 32 = v by bv_kernel]
    exact cont

def initialized (m : Ram) (p : Nat) : Ram :=
  let d := Tx.descriptorAtRank p
  memStore (memStore (memStore m (d+4) (0#32)) (d+8) (0x1620000#32)) (d+12) (0#32)

theorem initialized_frame (m : Ram) (p : Nat) : Frame Inputs m (initialized m p) :=
  (inputFrame m 0 ((inside p).sub 4 4 (by decide))).trans
    ((inputFrame _ 0x1620000 ((inside p).sub 8 4 (by decide))).trans
      (inputFrame _ 0 ((inside p).sub 12 4 (by decide))))

theorem writeCmd (ip : y.pc = 0x20957d)
    (ptr : 0x1604000#64 + y.regs[0] = Tx.descriptorAtRank p) :
    Sequence w p 1 y (fun z => z.pc = 0x209583 ∧ z.regs = y.regs ∧
      z.ram = memStore y.ram (Tx.descriptorAtRank p) (y.regs[1].setWidth 32)) := by
  have addr : y.regs[0] + 0x1604000#64 = Tx.descriptorAtRank p :=
    (BitVec.add_comm _ _).trans ptr
  refine HighCert.PublicTrack.dma ip20957d ip ?_ ?_ fun _ => .done ?_
  · change Inside Direct.FlowCert.Dma (y.regs[0]+0x1604000#64) 4
    rw [addr]
    exact (firstWord p).mono fun _ h => inputDma h.input
  · intro sample
    change HighCert.Journal (Log p) (.store (y.regs[0]+0x1604000#64) (y.regs[1].setWidth 32))
    rw [addr]
    exact logged (firstWord p) _
  · refine ⟨?_,rfl,?_⟩
    · change y.pc+6 = _
      rw [ip]
      rfl
    · change memStore y.ram (y.regs[0]+0x1604000#64) (y.regs[1].setWidth 32) = _
      rw [addr]

structure Written (p : Nat) (x y z : View) : Prop where
  pc : z.pc = 0x209583
  call : Caller x z
  tail : Tail p z.ram
  ram : z.ram = Direct.EgressRun.filled y.ram p (Direct.EgressRun.command p (x.regs[2].setWidth 32))

structure Prepared (p : Nat) (x z : View) : Prop where
  pc : z.pc = 0x20959b
  rcx : z.regs[1] = 0xa8001040
  eax : z.regs[0].setWidth 32 = (nextWord p).setWidth 32
  call : Caller x z
  tail : Tail (p+1) z.ram
  fields : Direct.EgressRun.Fields z.ram p (Direct.EgressRun.command p (x.regs[2].setWidth 32))

def Untouched (q : Addr) := Inputs q ∧ ¬ Window 0x62a9e6 2 q

theorem Written.inputs (wr : Written p x y z) : Frame Inputs y.ram z.ram := by
  rw [wr.ram]
  exact (initialized_frame y.ram p).trans (inputFrame _ _ (firstWord p))

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
