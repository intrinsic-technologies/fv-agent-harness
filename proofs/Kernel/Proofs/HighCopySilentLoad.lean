import Kernel.Proofs.HighCopySilentFlow
import Kernel.Proofs.HighCopySilentPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress.Silent
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry FlowCert NicAdmin
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {pc : Addr} {i h : Nat} {op : Form}

def ReadGuard (op : Form) (v : View) := op.guard v ∧ Reads op v

theorem Checked.NicAdmin.LoadSite.planPC (site : LoadSite pc op) (he : EnvValid c6iMetalLayout e)
    (pre : Live.Ready w e b) (backed : DmaBacked b.cpu.external)
    (ip : b.cpu.RIP = pc) (guard : ReadGuard op (view b))
    (noExec : pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    PlanCost w e sig (PC.protect (LoadCheck w e sig)) 1 i b (LoadResult w e sig pc op i b) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Live.Ready w e a ∧ DmaBacked a.cpu.external ∧
      Span e sig (Paused w e sig) i b k a ∧ Matches (view b) (view a) ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨pre,backed,.zero _ _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,ba,path,mt,fr⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,wit⟩ := site.measure ha ba (mt.pc.trans ip) (site.stable mt guard.1).1 clear
    exact ⟨c,o,wit.edge,⟨⟨.inr ⟨pc,op,wit⟩,
      fun eq => noExec ((mt.pc.trans ip).symm.trans eq)⟩,RunIngress.Silent.load wit (Reads.transfer guard.2 mt)⟩,⟨wit.after,wit.backedAfter,fr.trans wit.frame,
      k,a,o,rfl,path,mt,fr,wit⟩,wit.carries⟩
  · rintro k a _ _ ⟨ha,ba,path,mt,fr⟩ go
    have here : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (here.symm ▸ site.bytes.1) ha.precise ha.dma ha.bar go
    have det : Resume.Detour e sig (Paused w e sig) k a (k+2) c :=
      trip.trip.detour (.enter ha trip) (.leave trip)
    have q := det.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ p => p.quiet)
    have skip : PC.skip d := by
      unfold PC.skip
      rw [trip.trip.delivery.rip]
      decide
    refine ⟨_,c,trip.trip.detour ⟨⟨.inl (.enter ha trip),fun eq => noExec (here.symm.trans eq)⟩,
      quiet (.enter ha trip)⟩ ⟨⟨.inl (.leave trip),skip⟩,quiet (.leave trip)⟩,⟨ha.resume trip,
      NicExec.dmaThrough q.span ha.dma ba,path.trans det.span,mt.trans (Live.resumeMatches trip),
      fr.trans trip.trip.restore.frame⟩,trip.consumes⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem publicByte {p : Addr} (lo : 0x1600000 ≤ p.toNat) (hi : p.toNat < 0x1610000)
    (hash : p.toNat < 0x1605000 ∨ 0x1606000 ≤ p.toNat) : ¬ Excluded p := by
  rintro (⟨_,hp,_⟩ | ⟨stack,_⟩ | ⟨a,c,_⟩)
  · exact Nat.not_le.mpr hi hp
  · change _ ∧ p.toNat < 0x1209000 at stack
    omega
  · change 0x1605000 ≤ p.toNat at a
    change p.toNat < 0x1606000 at c
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem acqPublic (p : Addr) (area : DmaRun.AcqArea p) : ¬ Excluded p := by
  change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800 at area
  exact publicByte (by omega) (by omega) (.inl (by omega))

open NicBar

omit [Kernel.Proofs.NetworkConfig] in
theorem eventPublic (off n : Nat) (size : off + n ≤ 64) :
    Inside (fun p => ¬ Excluded p) (eventDst h + BitVec.ofNat 64 off) n := by
  rw [← eventAddr.dst]
  have bounds := eventBounds h
  unfold Inside eventAddr
  rw [addr_nat (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  exact publicByte (by omega) (by omega) (.inr (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem indexAddress {idx : Nat} {hi : idx < 32} (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[idx].toNat = 64 * (h%16)) :
    x.cpu.GPR[15] + (x.cpu.GPR[idx] <<< 0) = eventDst h := by
  have offset : x.cpu.GPR[idx] = BitVec.ofNat 64 (64 * (h%16)) :=
    BitVec.eq_of_toNat_eq (index.trans (addr_nat (n := 64 * (h%16)) (by omega)).symm)
  rw [base,offset,show BitVec.ofNat 64 (64*(h%16)) <<< 0 = BitVec.ofNat 64 (64*(h%16))
    by simp,← BitVec.ofNat_add]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Checked.NicBar.ownerGuardAt (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16)) : ReadGuard ownerOp (view x) := by
  refine ⟨Kernel.Proofs.Direct.NicBar.ownerGuardAt base index,Reads.load ?_⟩
  have ea : (view x).ea (.sib 15 (some 2) 0 (.d8 4)) 6 = eventDst h + 4 :=
    congrArg (fun p : Addr => p + 4) (indexAddress (idx := 2) (hi := by decide) base index)
  show Inside _ ((view x).ea (.sib 15 (some 2) 0 (.d8 4)) 6) 1
  rw [ea]
  exact eventPublic 4 1 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem Checked.NicBar.groupGuardAt (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[2].toNat = 64 * (h%16)) : ReadGuard groupOp (view x) := by
  refine ⟨Kernel.Proofs.Direct.NicBar.groupGuardAt base index,Reads.load ?_⟩
  have ea : (view x).ea (.sib 15 (some 2) 0 .none) 5 = eventDst h + 0 :=
    congrArg (fun p : Addr => p + 0) (indexAddress (idx := 2) (hi := by decide) base index)
  show Inside _ ((view x).ea (.sib 15 (some 2) 0 .none) 5) 2
  rw [ea]
  exact eventPublic 0 2 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem Checked.NicBar.payloadGuardAt (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[7].toNat = 64 * (h%16)) : ReadGuard payloadOp (view x) := by
  refine ⟨Kernel.Proofs.Direct.NicBar.payloadGuardAt base index,Reads.load ?_⟩
  have ea : (view x).ea (.sib 15 (some 7) 0 (.d8 0x10)) 5 = eventDst h + 16 :=
    congrArg (fun p : Addr => p + 16) (indexAddress (idx := 7) (hi := by decide) base index)
  show Inside _ ((view x).ea (.sib 15 (some 7) 0 (.d8 0x10)) 5) 4
  rw [ea]
  exact eventPublic 16 4 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem Checked.NicBar.Empty.loadGuard (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[1].toNat = 64 * (h%16)) : ReadGuard NicBar.Empty.op (view x) := by
  refine ⟨Kernel.Proofs.Direct.NicBar.Empty.loadGuard base index,Reads.load ?_⟩
  have ea : (view x).ea (.sib 15 (some 1) 0 (.d8 4)) 6 = eventDst h + 4 :=
    congrArg (fun p : Addr => p + 4) (indexAddress (idx := 1) (hi := by decide) base index)
  show Inside _ ((view x).ea (.sib 15 (some 1) 0 (.d8 4)) 6) 1
  rw [ea]
  exact eventPublic 4 1 (by decide)

end Kernel.Proofs.Direct.RunIngress.Silent
