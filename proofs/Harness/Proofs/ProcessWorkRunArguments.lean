import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessToolsSample
import Harness.Proofs.ProcessWorkPathsCompilerSpec
import Harness.Proofs.ToolsSharedLib
import Harness.Proofs.HybridLeafMath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness ToolsShared
open Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView (BytesAt)
open Harness.Spec.Headline.ToolIO

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {h : Nat} {p : Fin 16} {s : CPU}
    {a : Tools.Action} {x : Word} {n d : Nat}

theorem loadPointer (here : At r h p s) (area : Area x n) (fit : d+8 ≤ n) :
    ramReadU64 (fsRam r h) (KernelRamfs.userByte p x d) =
      memLoad s.external (bump x d) 64 := by
  rw [Low.Transfer.ramReadU64_eq_memLoad]
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  rw [storedByte_memLoad _ _ i hi]
  have span := mapArea area (d+i) (by omega)
  have bound : x.toNat + (d+i) < 2^32 + 2^26 := span.2.1
  have low : 2^32 ≤ x.toNat := by unfold Area at area; omega
  have addr := bump_nat x (d+i) (by omega)
  have eq : KernelRamfs.userByte p (bump x (d+i)) 0 =
      KernelRamfs.userByte p x d + BitVec.ofNat 64 i := by
    rw [KernelRamfs.userByte,KernelRamfs.userByte,addr,Nat.add_zero,
      show x.toNat+(d+i)-2^32 = x.toNat-2^32+d+i by omega,
      BitVec.ofNat_add (x.toNat-2^32+d) i,BitVec.add_assoc]
  have lift := here.ram (bump x (d+i)) (by rw [addr]; exact span)
  rw [eq,bump_add x d i] at lift
  exact congrArg (fun b : Option UInt8 => b.getD 0) lift

theorem scriptClean (under : Tools.UnderWork a.tool a.first) : (0 : UInt8) ∉ a.first.bytes := by
  obtain ⟨q,eq,_,clean,_⟩ := (ToolsArgs.canonical_buffer under).layout
  rw [List.append_cancel_right eq]
  exact clean

structure Vectors (s : CPU) (a : Tools.Action) : Prop where
  image : Loaded s.external
  script : Resident s.external 0x10002c0d0 (a.first.bytes ++ [0])
  argv : Area (gpr s 6) 24
  envp : Area (gpr s 2) 8
  program : memLoad s.external (gpr s 6) 64 = 0x1000031f4
  path : memLoad s.external (gpr s 6 + 8) 64 = 0x10002c0d0
  last : memLoad s.external (gpr s 6 + 16) 64 = 0
  empty : memLoad s.external (gpr s 2) 64 = 0

theorem Vectors.physical (v : Vectors s a) (here : At r h p s)
    (under : Tools.UnderWork a.tool a.first) :
    KernelRamfs.ArgvAt (fsRam r h) p (gpr s 6) (Workspace.argv a) ∧
    KernelRamfs.ArgvAt (fsRam r h) p (gpr s 2) [] := by
  refine ⟨⟨?_,?_⟩,⟨fun j hj => by simp at hj,?_⟩⟩
  · intro i hi
    have bound : i < 2 := hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have ptr := loadPointer (n := 24) (d := 0) here v.argv (by decide)
      rw [bump_zero,v.program] at ptr
      refine ⟨show (0 : UInt8) ∉ literal "tinycc" by decide,?_⟩
      change KernelRamfs.UserBytes (fsRam r h) p
        (ramReadU64 (fsRam r h) (KernelRamfs.userByte p (gpr s 6) 0)) (literal "tinycc" ++ [0])
      rw [ptr]
      have literalBytes : Resident s.external 0x1000031f4 (literal "tinycc" ++ [0]) :=
        (readOnly (xs := literal "tinycc" ++ [0]) v.image 0x1f4 (by decide) (by decide +kernel)).data
      exact (ProcessTools.virtual_iff (a := 0x1000031f4) (bs := literal "tinycc" ++ [0])
        here (mapArea (by unfold Area; decide))).mp literalBytes
    · have ptr := loadPointer (n := 24) (d := 8) here v.argv (by decide)
      rw [show bump (gpr s 6) 8 = gpr s 6 + 8 from rfl,v.path] at ptr
      refine ⟨scriptClean under,?_⟩
      change KernelRamfs.UserBytes (fsRam r h) p
        (ramReadU64 (fsRam r h) (KernelRamfs.userByte p (gpr s 6) 8)) (a.first.bytes ++ [0])
      rw [ptr]
      have area : Area 0x10002c0d0 (a.first.bytes ++ [0]).length := by
        have len := under.1
        refine .inl ⟨by decide,?_⟩
        change 0x10002c0d0 + _ ≤ _
        rw [List.length_append,List.length_singleton]
        omega
      exact (ProcessTools.virtual_iff (a := 0x10002c0d0) (bs := a.first.bytes ++ [0])
        here (mapArea area)).mp v.script
  · have ptr := loadPointer (n := 24) (d := 16) here v.argv (by decide)
    rw [show bump (gpr s 6) 16 = gpr s 6 + 16 from rfl,v.last] at ptr
    exact ptr
  · have ptr := loadPointer (n := 8) (d := 0) here v.envp (by decide)
    rw [bump_zero] at ptr
    exact ptr.trans v.empty

theorem compilerBytes (here : At r h p s) (maps : ProcessTools.Mappings (r.state h) p)
    (image : Loaded s.external) :
    BytesAt (r.state h) p 0x10000317f (literal "/work/bin/tinycc" ++ [0]) := by
  have data : Resident s.external 0x10000317f (literal "/work/bin/tinycc" ++ [0]) :=
    (readOnly (xs := literal "/work/bin/tinycc" ++ [0]) image 0x17f (by decide) (by decide +kernel)).data
  exact (ProcessTools.buffer_iff (a := 0x10000317f) (bs := literal "/work/bin/tinycc" ++ [0])
    here maps (by unfold Area; decide)).mp data

theorem Vectors.arguments {k m : Nat} (v : Vectors s a) (here : ProcessTools.Sample r h p s)
    (under : Tools.UnderWork a.tool a.first) (child : 3 ≤ p.val)
    (number : gpr s 0 = 23) (file : gpr s 7 = 0x10000317f)
    (paths : ProcessWorkspace.CompilerPath r k m) (lo : k ≤ h) (hi : h < k+m)
    (call : Kernel.Spec.Guarantees.ProcessView.Call Harness.Spec.Runtime.large r.state p h) :
    Arguments (r.state h) p (.exec Workspace.compiler (Workspace.argv a)) := by
  let u := { s with GPR := (r.state h).cpu.GPR }
  have argv : gpr u 6 = gpr s 6 := (here.equal.regs.gpr 6).symm
  have envp : gpr u 2 = gpr s 2 := (here.equal.regs.gpr 2).symm
  have which : (r.state h).cpu.GPR[7] = 0x10000317f :=
    (here.equal.regs.gpr 7).symm.trans file
  have projected : Vectors u a := by
    refine ⟨v.image,v.script,?_,?_,?_,?_,?_,?_⟩
    · rw [argv]; exact v.argv
    · rw [envp]; exact v.envp
    · rw [argv]; exact v.program
    · rw [argv]; exact v.path
    · rw [argv]; exact v.last
    · rw [envp]; exact v.empty
  refine ⟨congrArg BitVec.toNat (here.rax.trans number),child,?_,
    projected.physical here.project under⟩
  rw [which]
  exact paths lo hi call (compilerBytes (s := u) here.project here.maps projected.image)

end Harness.Proofs.ProcessWorkRun
