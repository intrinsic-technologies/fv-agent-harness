import Kernel.Proofs.ColdGuardSlotFcntlTrailSites
import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.ConsoleRunSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History (ProtectedByte)
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

abbrev Trail : Nat → View → (View → Prop) → Prop :=
  Kernel.Proofs.Registry.PC.Avoid.Cert ProtectedByte

structure Read (pc : Addr) (op : Form) : Prop where
  site : Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed pc op
  quiet : ∀ (x : View) sample, Avoids ProtectedByte (op.eval x sample).write.journal

abbrev ReadAt {pc : Addr} {op : Form} (_ : Site pc op) := Read pc op

theorem Trail.done {x : View} {Q : View → Prop} (h : Q x) : Trail 0 x Q := AvoidCert.done h

theorem Trail.issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (read : Read pc op) (ip : x.pc = pc) (g : op.guard x)
    (next : ∀ sample, Trail n ((op.eval x sample).apply x) Q) : Trail (n+1) x Q :=
  AvoidCert.issue read.site ip g (read.quiet x) next

section
variable {x : View} {Q R : View → Prop} {n m : Nat}
theorem Trail.bind (h : Trail n x Q) (next : ∀ y, Q y → Trail m y R) : Trail (n+m) x R :=
  AvoidCert.bind h next
end

macro "quiet_read " n:ident " from " site:ident : command =>
  `(theorem $n : ReadAt $site := ⟨mark _ _ $site rfl unchanged,fun _ _ => Avoids.nil⟩)

section
open Lean Elab Command
private def slot := `Kernel.Proofs.Direct.SlotModel
private def caller := `Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
private def scan := `Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
private def here := `Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet

private def replaceName (env : Environment) (n : Name) : Name := Id.run do
  if n == slot ++ `Site then return here ++ `Read
  if (slot ++ `Cert).isPrefixOf n then return n.replacePrefix (slot ++ `Cert) (here ++ `Trail)
  if n == caller ++ `AtRet.finish then return here ++ `AtRet.finish
  if let .str parent leaf := n then
    if parent == caller || parent == scan || parent == slot ++ `WordCompare then
      let candidate := Name.str here leaf
      if env.contains candidate then return candidate
  return n

private def replay (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      let r := replaceName env n
      if r == n then none else some (.const r us)
    | _ => none

elab "quiet_trace " dest:ident " from " src:ident : command => do
  let env ← getEnv
  let name := slot ++ src.getId
  let some (.thmInfo d) := env.find? name | throwError "Expected a slot theorem at {name}"
  let type := replay env d.type
  let value := replay env d.value
  liftCoreM (addDecl (.thmDecl { name := here ++ dest.getId, type, value, levelParams := d.levelParams }))
end

quiet_trace Trail.weaken from Cert.weaken
quiet_trace Trail.atPc from Cert.atPc
quiet_trace Trail.jcc from Cert.jcc
quiet_trace Trail.jump from Cert.jump
quiet_trace Trail.retTo from Cert.retTo

quiet_read ip202ec0 from Fcntl.ip202ec0
quiet_read ip202ec7 from Fcntl.ip202ec7
quiet_read ip202ecb from Fcntl.ip202ecb
quiet_read ip202ecd from Fcntl.ip202ecd
quiet_read ip202ed2 from Fcntl.ip202ed2
quiet_read ip202ed9 from Fcntl.ip202ed9
quiet_read ip202edc from SlotModel.WordCompare.ip202edc
quiet_read ip202ee0 from Fcntl.ip202ee0
quiet_read ip202ee4 from Fcntl.ip202ee4
quiet_read ip202ee8 from Fcntl.ip202ee8
quiet_read ip202eec from Fcntl.ip202eec
quiet_read ip202eef from Fcntl.ip202eef
quiet_read ip202ef1 from Fcntl.ip202ef1
quiet_read ip202ef2 from Fcntl.ip202ef2
quiet_read ip202ef9 from Fcntl.ip202ef9
quiet_read ip202efd from Fcntl.ip202efd
quiet_read ip202eff from Fcntl.ip202eff
quiet_read ip202f02 from Fcntl.ip202f02
quiet_read ip202f04 from Fcntl.ip202f04
quiet_read ip202f08 from Fcntl.ip202f08
quiet_read ip202f0a from Fcntl.ip202f0a
quiet_read ip202f0c from Fcntl.ip202f0c
quiet_read ip202f14 from Fcntl.ip202f14
quiet_read ip202f17 from Fcntl.ip202f17
quiet_read ip202f18 from Fcntl.ip202f18
quiet_read ip202f1c from Fcntl.ip202f1c
quiet_read ip202f1e from Fcntl.ip202f1e
quiet_read ip202f25 from Fcntl.ip202f25
quiet_read ip202f27 from SlotModel.WordCompare.Alloc.Inline.ip202f27
quiet_read ip202f2b from SlotModel.WordCompare.Alloc.Inline.ip202f2b
quiet_read ip202f2d from SlotModel.WordCompare.Alloc.Inline.ip202f2d
quiet_read ip202f30 from SlotModel.WordCompare.ip202f30
quiet_read ip202f39 from SlotModel.WordCompare.Alloc.Inline.ip202f39
quiet_read ip202f3b from SlotModel.WordCompare.Alloc.Inline.ip202f3b
quiet_read ip202f3e from SlotModel.WordCompare.Alloc.Inline.ip202f3e
quiet_read ip202f41 from SlotModel.WordCompare.Alloc.Inline.ip202f41
quiet_read ip202f43 from SlotModel.WordCompare.Alloc.Inline.ip202f43
quiet_read ip202f4a from SlotModel.WordCompare.Alloc.Inline.ip202f4a
quiet_read ip202f4c from Fcntl.ip202f4c
quiet_read ip202f54 from Fcntl.ip202f54
quiet_read ip202f56 from Fcntl.ip202f56
quiet_read ip202f59 from Fcntl.ip202f59
quiet_read ip202f62 from Fcntl.ip202f62
quiet_read ip202f64 from Fcntl.ip202f64
quiet_read ip202f65 from SlotModel.WordCompare.Alloc.Inline.ip202f65
quiet_read ip202f68 from SlotModel.WordCompare.Alloc.Inline.ip202f68
quiet_read ip202f6b from SlotModel.WordCompare.Alloc.Inline.ip202f6b
quiet_read ip202f6e from Fcntl.ip202f6e
quiet_read ip202f7b from Fcntl.ip202f7b
quiet_read ip202f82 from Fcntl.ip202f82
quiet_read ip202f86 from Fcntl.ip202f86
quiet_read ip202f88 from Fcntl.ip202f88
quiet_read ip202f91 from Fcntl.ip202f91
quiet_read ip202f9a from Fcntl.ip202f9a
quiet_read ip202f9d from Fcntl.ip202f9d
quiet_read ip202f9f from Fcntl.ip202f9f
quiet_read ip202faa from Fcntl.ip202faa
quiet_read ip202fad from Fcntl.ip202fad
quiet_read ip202fb6 from Fcntl.ip202fb6
quiet_read ip202fb8 from Fcntl.ip202fb8
quiet_read ip202fe5 from Fcntl.ip202fe5
quiet_read ip202fe9 from Fcntl.ip202fe9
quiet_read ip202ffd from Fcntl.ip202ffd
quiet_read ip203001 from Fcntl.ip203001
quiet_read ip203002 from Fcntl.ip203002
quiet_read ip203004 from Fcntl.ip203004
quiet_read ip203006 from Fcntl.ip203006
quiet_read ip203008 from Fcntl.ip203008
quiet_read ip20300a from Fcntl.ip20300a
quiet_read ip20300b from Fcntl.ip20300b

quiet_trace checkBound from FsRun.Fcntl.checkBound
quiet_trace checkWord from FsRun.Fcntl.checkWord
quiet_trace testResult from FsRun.Fcntl.testResult
quiet_trace lookup from FsRun.Fcntl.lookup
quiet_trace highCmd from FsRun.Fcntl.highCmd
quiet_trace lowCmd from FsRun.Fcntl.lowCmd
quiet_trace route from FsRun.Fcntl.route
quiet_trace AtRet.finish from FsRun.Fcntl.AtRet.finish
quiet_trace get from FsRun.Fcntl.get
quiet_trace load from FsRun.Fcntl.load
quiet_trace checkFree from FsRun.Fcntl.checkFree
quiet_trace restore from FsRun.Fcntl.restore

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
