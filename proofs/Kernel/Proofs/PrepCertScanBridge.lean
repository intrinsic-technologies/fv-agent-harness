import Kernel.Proofs.PrepCertScanSetup
import Kernel.Proofs.PrepParamsLengthState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepCert.ScanSetup
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv}
variable {x y : View} {m : Ram} {a : Addr} {r : PhysRange}

theorem preserveSpan (p : PrepParams.Post w l e x y) (s : Stored x.ram a r)
    (lo : 0x123ff30 ≤ a.toNat) (hi : a.toNat+8 ≤ 0x123ff50) : Stored y.ram a r := by
  have off : (a+4).toNat = a.toNat + 4 := by
    simp only [BitVec.toNat_add,BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · refine (p.writes.kept.load ?_).trans s.lo
    refine ⟨by omega,by omega,?_⟩
    intro q lower _
    unfold PrepParams.Outside
    omega
  · refine (p.writes.kept.load ?_).trans s.hi
    refine ⟨by omega,by omega,?_⟩
    intro q lower _
    unfold PrepParams.Outside
    omega

theorem Entry.ofParams (p : PrepParams.Post w l e x y)
    (count : x.regs[12] = bump l.sources.length) (info : x.regs[15] = l.info)
    (infoSpan : Stored x.ram 0x123ff30 ⟨l.info,52⟩)
    (mapSpan : Stored x.ram 0x123ff38 ⟨l.map,24*l.entries.length⟩)
    (modsSpan : Stored x.ram 0x123ff40 ⟨l.mods,16*l.sources.length⟩)
    (cmdSpan : Stored x.ram 0x123ff48 ⟨l.cmd,256⟩) : Entry w l e y :=
  ⟨p.pc,p.sp,p.bp,p.count.trans count,p.len,p.info.trans info,p.bank,p.valid,
    preserveSpan p infoSpan (by decide) (by decide),
    preserveSpan p mapSpan (by decide) (by decide),
    preserveSpan p modsSpan (by decide) (by decide),
    (preserveSpan p cmdSpan (by decide) (by decide)).lo⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Post.params (h : Post w l m y) (decoded : PrepParams.Result e m) :
    PrepParams.Result e y.ram := by
  apply decoded.frame
  apply h.frame.mono
  intro q inside
  unfold Window at inside
  exact .inl (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem Post.ret (h : Post w l m y) (ret : memLoad m 0x123fff8 64 = 0x20034b) :
    memLoad y.ram 0x123fff8 64 = 0x20034b := by
  refine (h.frame.load ?_).trans ret
  refine ⟨by decide,by decide,?_⟩
  intro q lower _
  change 0x123fff8 ≤ q.toNat at lower
  exact .inr (by omega)

theorem fromParams (p : PrepParams.Post w l e x y)
    (count : x.regs[12] = bump l.sources.length) (info : x.regs[15] = l.info)
    (infoSpan : Stored x.ram 0x123ff30 ⟨l.info,52⟩)
    (mapSpan : Stored x.ram 0x123ff38 ⟨l.map,24*l.entries.length⟩)
    (modsSpan : Stored x.ram 0x123ff40 ⟨l.mods,16*l.sources.length⟩)
    (cmdSpan : Stored x.ram 0x123ff48 ⟨l.cmd,256⟩)
    (ret : memLoad x.ram 0x123fff8 64 = 0x20034b) :
    Cert w l 20 y (fun z => Post w l y.ram z ∧ PrepParams.Result e z.ram ∧
      memLoad z.ram 0x123fff8 64 = 0x20034b) := by
  have kept : memLoad y.ram 0x123fff8 64 = 0x20034b := by
    refine (p.writes.kept.load ?_).trans ret
    refine ⟨by decide,by decide,?_⟩
    intro q lower _
    change 0x123fff8 ≤ q.toNat at lower
    unfold PrepParams.Outside
    omega
  exact (execute (Entry.ofParams p count info infoSpan mapSpan modsSpan cmdSpan)).weaken
    fun _ h => ⟨h,h.params p.result,h.ret kept⟩

end Kernel.Proofs.Direct.PrepCert.ScanSetup
