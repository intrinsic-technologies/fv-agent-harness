import Kernel.Proofs.FamilyPathsResolveTracks

namespace Kernel.Proofs.Direct.ProcessSetup
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Transport
open SlotModel.FsRun.Resolve
set_option autoImplicit false

def binPath : List UInt8 := [47,119,111,114,107,47,98,105,110,0]

def Source (m : Ram) : Prop :=
  ∀ j (hj : j < binPath.length), userMappedByte m (0x10002c0d0 + j) binPath[j] 1

def BinBytes (m : Ram) (a : Addr) : Prop :=
  ∀ j (hj : j < binPath.length), memLoad m (a + bump j) 8 = binPath[j].toBitVec

structure BinCopied (x : View) (s ret : Addr) (y : View) : Prop where
  copied : Copied x s ret y
  length : y.regs[0] = bump 9
  nul : Terminated y.ram x.regs[2] 9
  bytes : BinBytes y.ram x.regs[2]

def CopyBin : Prop :=
  ∀ {x y z : View} {s ret : Addr},
    Called x s y → Stack s → memLoad x.ram (s+184) 64 = ret →
    x.regs[7] = proc KernelLinkMap.pinned 1 → Buffer x.regs[2] →
    Direct.UserMap.LayoutWords x.ram → UserState.Tree x.ram 1 → UserRun.SlotBacked x.ram 1 →
    x.regs[6] = 0x10002c0d0 → Source x.ram →
    Direct.UserCopy.Str.Post 1 (s+16) 0x203f41 y z → BinCopied x s ret z

end Kernel.Proofs.Direct.ProcessSetup
