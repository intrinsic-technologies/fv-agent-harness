import Kernel.Proofs.ServiceReplayRx
import Kernel.Proofs.ServiceReplayCommand
import Kernel.Proofs.RunIngressInputs
import Kernel.Proofs.DmaRunControlWrites

namespace Kernel.Proofs.Direct.Service.Replay
open X86.Machine Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open DmaRun (SafeCommand SafeAdmin AcqTarget ReadTarget)
open RunIngress (AqLayout)
openEnaInternals
openEnaReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Config} {m : Ram} {s : Step cfg m}

private theorem part {out : Nat}
    (addr : ∀ j < 64, cfg.writable (BitVec.ofNat 64 (out+j)))
    (t : Step cfg m) (off len v : Nat) (fits : off + len ≤ 64) :
    Physical.putField (erase t) (out+off) len v = erase (putField t (out+off) len v) := by
  apply scalar
  intro j hj
  rw [Nat.add_assoc]
  exact addr _ (by omega)

private theorem startId {out : Nat}
    (addr : ∀ j < 64, cfg.writable (BitVec.ofNat 64 (out+j))) (t : Step cfg m) (v : Nat) :
    Physical.putField (erase t) out 2 v = erase (putField t out 2 v) := by
  apply scalar
  exact fun j hj => addr j (by omega)

private theorem merge {p : Prop} [Decidable p] (x y : Step cfg m) :
    (if p then erase x else erase y) = erase (if p then x else y) := by
  split <;> rfl

private theorem reply {p : Prop} [Decidable p] (x : Step cfg m) (n : Nat)
    (y : Step cfg m × Nat) :
    (if p then (erase x,n) else Prod.map erase id y) =
      Prod.map erase id (if p then (x,n) else y) := by
  split <;> rfl

private theorem one (i : Input) (cmd : ByteArray) (safe : SafeCommand cmd)
    (dma : cfg.dma = c6iMetalLayout.nicDma)
    (wire : readBytes s.ram (ringEntry enaAqBase 32 64 s.nic.adminHead) 64 = some cmd) :
    Both (fun x y => x = erase y)
      (Physical.adminOne i enaAqBase enaAcqBase 32 32 (erase s))
      (adminOne i enaAqBase enaAcqBase 32 32 s) := by
  let out := ringEntry enaAcqBase 32 64 s.nic.adminHead
  have addr : ∀ j < 64, cfg.writable (BitVec.ofNat 64 (out+j)) := by
    intro j hj
    have lo : 0x1602000 ≤ out := Nat.le_add_right _ _
    have hi : out+64 ≤ 0x1602800 := by
      change 0x1602000 + s.nic.adminHead % 32 * 64 + 64 ≤ 0x1602800
      omega
    exact aperture dma (by omega) (by omega)
  have fst (x : Step cfg m × Nat) : (Prod.map erase id x).1 = erase x.1 := rfl
  have snd (x : Step cfg m × Nat) : (Prod.map erase id x).2 = x.2 := rfl
  simp only [Physical.adminOne,adminOne,nic,ram,wire]
  apply Both.common
  intro _
  simp only [bind,Option.bind_some]
  apply Both.some
  dsimp only [out] at addr
  simp (disch := decide) only [part addr,startId addr,command _ _ _ dma safe addr,
    reply,fst,snd,nic,ctrl,merge]
  rfl

theorem admin (i : Input) (tail : Nat) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (aq : AqLayout cfg s.ram)
    (acq : regWord cfg s.ram Reg.acqBase 8 = enaAcqBase)
    (depth : regWord cfg s.ram Reg.acqCaps 4 % 65536 = 32)
    (count : advance s.nic.adminHead tail 32 = some 1)
    (entry : ∃ cmd, readBytes s.ram (ringEntry enaAqBase 32 64 s.nic.adminHead) 64 = some cmd ∧
      SafeCommand cmd) :
    Physical.adminNotify i (erase s) tail = erase (adminNotify i s tail) := by
  obtain ⟨cmd,wire,safe⟩ := entry
  have aqFit : cfg.inDma enaAqBase (32 * 64) = true := insideDma dma (by decide) (by decide)
  have acqFit : cfg.inDma enaAcqBase (32 * 64) = true := insideDma dma (by decide) (by decide)
  simp only [Physical.adminNotify,adminNotify,Id.run,pure,nic,ram,aq.1,aq.2,acq,depth,
    ring (depth := 32) (stride := 64) aqFit,ring (depth := 32) (stride := 64) acqFit,
    Nat.min_self,count]
  split
  · rfl
  split
  · rfl
  have eq := one i cmd safe dma wire
  rw [consume,consume]
  generalize Physical.adminOne i enaAqBase enaAcqBase 32 32 (erase s) = x at eq ⊢
  generalize adminOne i enaAqBase enaAcqBase 32 32 s = y at eq ⊢
  cases eq with
  | none => rfl
  | some h => exact h

private theorem preserved {n : Ram} (keep : Frame cfg.bar0Range.contains m n)
    {off len : Nat} (bound : off + len ≤ barSize) :
    regWord cfg n off len = regWord cfg m off len := by
  have eq : readBytes n (cfg.mmioBase.toNat + off) len =
      readBytes m (cfg.mmioBase.toNat + off) len := by
    apply read_agree
    intro j hj
    rw [Nat.add_assoc]
    exact keep _ (bar_inside cfg (by omega))
  unfold regWord
  rw [eq]

theorem afterRead (i : Input) (read : ReadTarget s)
    (aq : s.nic.ctrl.adminTail.isSome → i.adminReady → AqLayout cfg s.ram)
    (safe : i.adminReady → SafeAdmin s.nic s.ram) :
    let t := NicBar.readPhase s i
    ∀ tail, t.nic.ctrl.adminTail = some tail → i.adminReady →
      AqLayout cfg t.ram ∧ advance t.nic.adminHead tail 32 = some 1 ∧
      ∃ cmd, readBytes t.ram (ringEntry enaAqBase 32 64 t.nic.adminHead) 64 = some cmd ∧
        SafeCommand cmd := by
  intro t tail pending ready
  have same : t.nic.ctrl.adminTail = s.nic.ctrl.adminTail ∧ t.nic.adminHead = s.nic.adminHead := by
    simp only [t,NicBar.readPhase]
    split
    · split
      · simp only [readless]
        split
        · simp only [RunService.field_nic]
          exact ⟨rfl,rfl⟩
        · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  rw [same.1] at pending
  rw [same.2]
  obtain ⟨count,cmd,wire,ok⟩ := safe ready tail pending
  have stores := DmaRun.read_writes s i read
  have keep := stores.bar (by intro a ha; omega)
  refine ⟨?_,count,cmd,?_,ok⟩
  · unfold AqLayout
    dsimp only [t]
    rw [preserved keep (off := Reg.aqBase) (len := 8) (by decide),
      preserved keep (off := Reg.aqCaps) (len := 4) (by decide)]
    exact aq (by rw [pending]; rfl) ready
  · refine Eq.trans ?_ wire
    apply read_agree
    intro j hj
    have unchanged := stores.frame (P := fun p => 0x1601000 ≤ p.toNat)
      (by intro p ha hp; omega)
    apply unchanged
    change 0x1601000 ≤ (BitVec.ofNat 64 (0x1601000 + s.nic.adminHead % 32 * 64 + j)).toNat
    rw [addr_nat (by omega)]
    omega

end Kernel.Proofs.Direct.Service.Replay
