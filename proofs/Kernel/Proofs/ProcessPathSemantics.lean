import Kernel.Proofs.ProcessFilesOther
import Kernel.Proofs.ProcessFilesPaths
import Kernel.Proofs.ProcessFilesResolve
import Kernel.Proofs.FamilyFilesResolveEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun
set_option autoImplicit false

structure Links (m : Ram) : Prop where
  root : inoParent m 0 = 0
  single : ∀ u : Inode, u ≠ 0 → inoId m u.val ≠ 0 → inoNlink m u.val ≠ 0 →
    inoNlink m u.val = 1

def Siblings (m : Ram) : Prop :=
  ∀ (u v : Inode) (name : List UInt8), u ≠ 0 → v ≠ 0 →
    generation m u ≠ 0 → generation m v ≠ 0 →
    ramReadU32 m (inode u + 28) = 1 → ramReadU32 m (inode v + 28) = 1 →
    parent m u = parent m v → nameAt m u name → nameAt m v name → u = v

def Unique : Prop :=
  ∀ {m : Ram}, Siblings m → ∀ {path : Path} {u v : Inode},
    AtPath m path u → AtPath m path v → u = v

structure Name (m : Ram) (a : Addr) (name : List UInt8) : Prop where
  nonempty : name ≠ []
  bound : name.length ≤ 60
  clean : 0 ∉ name
  bytes : ∀ j (h : j < name.length), memLoad m (a + BitVec.ofNat 64 j) 8 = name[j].toBitVec
  nul : memLoad m (a + BitVec.ofNat 64 name.length) 8 = 0

def Named (m : Ram) (path : Path) (z : View) (dir buf : Addr) : Prop :=
  ∃ (d : Inode) (name : List UInt8) (base : Path),
    path = base ++ [name] ∧ AtPath m base d ∧ mode m d &&& 0o170000 = 0o40000 ∧
    d.val = (memLoad z.ram dir 32).toNat ∧ Name z.ram buf name

structure Lookup (m : Ram) (path : Path) (z : View) (dir ino buf : Addr) : Prop where
  present : ∀ u : Inode, u.val = (memLoad z.ram ino 32).toNat → AtPath m path u
  missing : memLoad z.ram ino 32 = 0xffffffff → Named m path z dir buf
  named : memLoad z.ram buf 8 ≠ 0 → Named m path z dir buf

structure Source (x a : PlatformState) (i : Fin 16) (va : Nat) : Prop where
  «meta» : MetaAgree x.cpu.external a.cpu.external
  cwd : Resolve.cwd x.cpu.external i = Resolve.cwd a.cpu.external i
  bytes : ∀ data, ProcessView.BytesAt x i va data → ProcessView.BytesAt a i va data

structure Post (a : PlatformState) (i : Fin 16) (s ret : Addr) (z : View) : Prop where
  signed : Resolve.Signed.Post (view a) s ret z
  linked : Resolve.Linked.Post (view a) s ret z
  lookup : z.regs[0] = 0 → ∀ {x : PlatformState} {va : Nat},
    Source x a i va → (view a).regs[6].toNat = va → Links x.cpu.external →
    ∀ {path}, PathAt x i va path →
      Lookup x.cpu.external path z (view a).regs[1] (view a).regs[8] (view a).regs[9]

def Plan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {s ret : Addr} {i : Fin 16} {k : Nat},
    KernelHandler w e sig → FamilyFiles.ResolveInputs w e i a →
    KernelState a → restricted w a.cpu.external →
    (view a).pc = 0x203f10 → (view a).regs[4] = s+184 →
    Resolve.Stack s → memLoad (view a).ram (s+184) 64 = ret →
    (view a).regs[7] = Transport.proc KernelLinkMap.pinned i →
    Resolve.Buffer (view a).regs[2] → Resolve.NameBuf (view a).regs[9] →
    Separate (view a).regs[2] 256 (view a).regs[9] 61 → Resolve.Outputs (view a) s →
    ret.toNat < 2^30 →
    ∃ cost, 0 < cost ∧ ProcessFiles.Ordinary.Cost e sig (Resolve.CallTickS w e sig) cost k a
      (fun t c => Resolve.CallResult w e sig k a s ret t c ∧
        ∃ z, Post a i s ret z ∧ Matches z (view c))

end Kernel.Proofs.Direct.ProcessPath
