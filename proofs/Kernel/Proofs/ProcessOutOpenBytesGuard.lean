import Kernel.Proofs.ProcessOutOpenBytesTrack
import Kernel.Proofs.ProcessOutOpenDescriptor

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert Avoids)
open Registry.PC.Avoid (markOther)
open Registry.PC.Mx (unchanged)
open NetRun.DenialVisit (Widen LeafCert)
open SlotModel.FsRun SlotModel.FsRun.Open
open SlotModel.FsRecovery.Close (ReleaseAll)
open SlotModel.FsRun.SysOpen (Area release_input)
open RunGuardCold.Fresh (SegEnd)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

def Payload (p : Addr) : Prop := ∃ i, i < 256 ∧ Data i p

theorem Payload.bounds {p : Addr} (h : Payload p) : 0x222ae0 ≤ p.toNat ∧ p.toNat < 0x4292e0 := by
  obtain ⟨i,hi,win⟩ := h
  exact win.table hi

theorem Payload.input {p : Addr} (h : Payload p) : Inputs p := by
  obtain ⟨i,hi,win⟩ := h
  exact win.input hi

theorem refs {i : Nat} {p : Addr} (hi : i < 256)
    (atField : Window ((inodeAddr i).toNat + 32) 4 p) : ¬ Payload p := by
  rintro ⟨j,hj,h⟩
  by_cases eq : j = i
  · subst j
    unfold Data Window at h
    unfold Window at atField
    omega
  exact (dataOther hj hi eq h).2.1 (by unfold Window at atField ⊢; omega)

def Release (p : Addr) : Prop := ReleaseAll p ∨ Payload p

def Journal (p : Addr) : Prop := Registry.PC.Journal.kept p ∨ Payload p

theorem widen (q : Addr) (h : Widen Release q) : Widen Journal q := by
  rcases h with (old | mem) | other
  · exact .inl (.inl (SlotModel.FsRecovery.Close.ReleaseP.kept old))
  · exact .inl (.inr mem)
  · exact .inr other

theorem area (q : Addr) (h : Widen Release q) : ¬ Area q := by
  rcases h with (old | mem) | other
  · exact SlotModel.FsRun.SysOpen.release_area q (.inl old)
  · have := mem.bounds
    unfold Area Window
    omega
  · exact SlotModel.FsRun.SysOpen.release_area q (.inr other)

theorem guardStore {a : Addr} {k : Nat} {v : BitVec k} {P : Addr → Prop}
    (old : Avoids (Widen P) (Write.store a v).journal)
    (hi : a.toNat + k/8 ≤ 2^64) (away : ∀ q, Window a.toNat (k/8) q → ¬ Payload q) :
    Avoids (Widen (fun q => P q ∨ Payload q)) (Write.store a v).journal := by
  have extra : Avoids Payload (Write.store a v).journal := .store old.1 away hi
  refine ⟨old.1,?_⟩
  rintro q b mem ((prev | field) | passive)
  · exact old.2 q b mem (.inl prev)
  · exact extra.2 q b mem field
  · exact old.2 q b mem (.inr passive)

open Kernel.Proofs.KernelObjects.FdPipe ForkTables OpenArgs
open SlotModel.FsRun.Open.Ofile
theorem inc {x : View} {i : Nat} (hi : i < 256) (pc : x.pc = 0x2021ab)
    (refAddr : x.regs[8] = inodeAddr i + 32) :
    LeafCert Release 3 x (fun y => y.pc = 0x2021c0 ∧ y.regs = Vector.set x.regs 0 x.regs[10] ∧
      y.ram = addRef x.ram i) := by
  have bounds := inodeAddr_bounds hi
  have pos : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2021ab rfl unchanged rfl) with [incMem32X,refAddr]
  · exact (SlotModel.FsRecovery.Inode.inode hi).sub 32 4 (by decide)
  · refine guardStore (a := inodeAddr i + 32)
      (Ofile.Lift.widenAvoid (Paths.inodeWrite (off := 32) hi (by decide)))
      (by omega) ?_
    intro q win
    apply refs hi
    unfold Window at win ⊢
    omega
  jstep (markOther _ _ ip2021ae rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ ip2021b1 rfl unchanged rfl) with []
  all_goals try exact trivial
  exact .done ⟨rfl,rfl,rfl⟩

theorem input (q : Addr) (h : Widen Release q) : Inputs q := by
  rcases h with (old | mem) | other
  · exact release_input q (.inl old)
  · exact mem.input
  · exact other.input

theorem subset (q : Addr) (h : Widen ReleaseAll q) : Widen Release q :=
  h.imp_left Or.inl

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k n : Nat} {x : View} {Q : View → Prop} {S : Resume.Post}

theorem relStepRP (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (cert : LeafCert Release n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → restricted w c.cpu.external → Q y →
      Matches y (view c) → ∃ m, Tracked e sig Step m l c S) :
    ∃ m, Tracked e sig Step m k a S := by
  have path := Bytes.follow (k := k) (b := b) handler rd kc mt cert input subset
    (fun _ j hj _ _ h => .inl (.inr ⟨j,hj,h⟩))
  obtain ⟨m,total⟩ := Tracked.bindVariable path (S := S) (by
    rintro l c ⟨seg,hc,y,q,rel⟩
    exact next l c y seg (hc hm) q rel)
  exact ⟨n+m,total⟩

theorem relStepP (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : LeafCert Release n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ m, Tracked e sig Step m l c S) :
    ∃ m, Tracked e sig Step m k a S := by
  have path := Bytes.follow (k := k) (b := b) handler rd kc mt cert input subset
    (fun _ j hj _ _ h => .inl (.inr ⟨j,hj,h⟩))
  obtain ⟨m,total⟩ := Tracked.bindVariable path (S := S) (by
    rintro l c ⟨seg,_,y,q,rel⟩
    exact next l c y seg q rel)
  exact ⟨n+m,total⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
