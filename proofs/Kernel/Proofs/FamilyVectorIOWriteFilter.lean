import Kernel.Proofs.FamilyVectorIOWriteDw
import Kernel.Proofs.FamilyVectorIOReap
import Kernel.Proofs.NicAdminMacWriteFilter

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure WRoundF (w : InitialWorld) (i : Fin 16) (t ret : Addr) (x : View) (k : Nat) (acc : Addr)
    (c : View) : Prop where
  head : Head t (t+64 + bump (16*k)) c
  bx : c.regs[3] = x.regs[1] - bump k
  r12 : c.regs[12] = efault
  r13 : c.regs[13] = acc
  r15 : c.regs[15] = x.regs[7]
  lt : k < x.regs[1].toNat
  words : UserCopy.Words (t+328) ret x c.ram
  fd : memLoad c.ram (t+320) 64 = x.regs[6]
  kept : Frame SysTransition.WriteInputs x.ram c.ram
  drv : Frame DwordCompare.Write.FilterDriverWindow x.ram c.ram
  high : Frame (HighStack t) x.ram c.ram
  io : DwordCompare.Write.Resources c.ram
  tree : UserState.Tree c.ram i
  present : Direct.Present c.ram
  tables : Direct.FsRun.RuntimeTables w c.ram
  chan : Direct.FsRun.SameChannels x.ram c.ram

structure WInnerF (w : InitialWorld) (i : Fin 16) (t : Addr) (x : View) (c d : View) : Prop where
  src : DwordCompare.Write.Source w i (t-48) 0x202a43 d
  bx : d.regs[3] = c.regs[3]
  bp : d.regs[5] = c.regs[5]
  r12 : d.regs[12] = c.regs[12]
  r13 : d.regs[13] = c.regs[13]
  r14 : d.regs[14] = c.regs[14]
  r15 : d.regs[15] = c.regs[15]
  above : Frame (Kept56 t) c.ram d.ram
  kept : Frame SysTransition.WriteInputs x.ram d.ram
  drv : Frame DwordCompare.Write.FilterDriverWindow x.ram d.ram
  high : Frame (HighStack t) x.ram d.ram
  io : DwordCompare.Write.Resources d.ram
  chan : Direct.FsRun.SameChannels x.ram d.ram

structure WBackF (w : InitialWorld) (i : Fin 16) (t : Addr) (x : View) (c f : View) : Prop where
  pc : f.pc = 0x202a43
  sp : f.regs[4] = t+64
  bx : f.regs[3] = c.regs[3]
  bp : f.regs[5] = c.regs[5]
  r12 : f.regs[12] = c.regs[12]
  r13 : f.regs[13] = c.regs[13]
  r14 : f.regs[14] = c.regs[14]
  r15 : f.regs[15] = c.regs[15]
  above : Frame (Kept56 t) c.ram f.ram
  kept : Frame SysTransition.WriteInputs x.ram f.ram
  drv : Frame DwordCompare.Write.FilterDriverWindow x.ram f.ram
  high : Frame (HighStack t) x.ram f.ram
  io : DwordCompare.Write.Resources f.ram
  tree : UserState.Tree f.ram i
  present : Direct.Present f.ram
  tables : Direct.FsRun.RuntimeTables w f.ram
  chan : Direct.FsRun.SameChannels x.ram f.ram

structure WCopiedF (w : InitialWorld) (i : Fin 16) (t ret : Addr) (x v : View) : Prop where
  pc : v.pc = 0x2029ff
  sp : v.regs[4] = t+64
  bx : v.regs[3] = x.regs[1]
  bp : v.regs[5] = t+368
  r15 : v.regs[15] = x.regs[7]
  words : UserCopy.Words (t+328) ret x v.ram
  fd : memLoad v.ram (t+320) 64 = x.regs[6]
  kept : Frame SysTransition.WriteInputs x.ram v.ram
  drv : Frame DwordCompare.Write.FilterDriverWindow x.ram v.ram
  high : Frame (HighStack t) x.ram v.ram
  io : DwordCompare.Write.Resources v.ram
  tree : UserState.Tree v.ram i
  present : Direct.Present v.ram
  tables : Direct.FsRun.RuntimeTables w v.ram
  chan : Direct.FsRun.SameChannels x.ram v.ram

structure WAtExitF (w : InitialWorld) (t ret : Addr) (x g : View) : Prop where
  pc : g.pc = 0x202a9f
  sp : g.regs[4] = t+64
  words : UserCopy.Words (t+328) ret x g.ram
  kept : Frame SysTransition.WriteInputs x.ram g.ram
  drv : Frame DwordCompare.Write.FilterDriverWindow x.ram g.ram
  high : Frame (HighStack t) x.ram g.ram
  tables : Direct.FsRun.RuntimeTables w g.ram
  chan : Direct.FsRun.SameChannels x.ram g.ram

structure WritevDoneF (w : InitialWorld) (t ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = t+384
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]
  kept : Frame SysTransition.WriteInputs x.ram y.ram
  drv : Frame DwordCompare.Write.FilterDriverWindow x.ram y.ram
  high : Frame (HighStack t) x.ram y.ram
  tables : Direct.FsRun.RuntimeTables w y.ram
  chan : Direct.FsRun.SameChannels x.ram y.ram

theorem driverInF {q : Addr} (hq : DwordCompare.Write.FilterDriverWindow q) : Inputs q := by
  unfold DwordCompare.Write.FilterDriverWindow at hq
  exact .inl (.inl ⟨by omega,by omega⟩)

theorem fdwBelow {q : Addr} (hq : DwordCompare.Write.FilterDriverWindow q) : q.toNat < 0x62a9ec := by
  unfold DwordCompare.Write.FilterDriverWindow at hq
  omega

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.FilterReplay
open Lean Elab Command

private def wv : Name := `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
private def structs : List Name := [`WRound,`WInner,`WBack,`WCopied,`WAtExit,`WritevDone]
private def dw : Name := `Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.DriverWindow
private def fdw : Name := `Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FilterDriverWindow

private def table : List (Name × Name) :=
  [(dw, fdw), (dw ++ `eq_1, fdw ++ `eq_1), (dw ++ `eq_def, fdw ++ `eq_def),
   (wv ++ `driverIn, wv ++ `driverInF),
   (wv ++ `dwBelow, wv ++ `fdwBelow),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev ++ `callPlanW, `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalF ++ `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev ++ `callPlanWd),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev ++ `startPlanW, `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalF ++ `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev ++ `startPlanWd),
   (`Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev ++ `invalidPlanW, `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalF ++ `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev ++ `invalidPlanWd),
   (`Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.RawPost.driver,
     `Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.RawPost.filterDriver)]

private def target (n : Name) : Name := `Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalF ++ n

private def structMap (env : Environment) (n : Name) : Option Name := Id.run do
  for s in structs do
    let base := wv ++ s
    let copy := wv ++ (s.appendAfter "F")
    if n == base then return some copy
    if base.isPrefixOf n then
      let last := match n with | .str _ l => l | _ => ""
      if last.startsWith "_" || last.startsWith "match_" then return none
      let m := n.replacePrefix base copy
      if env.contains m then return some m
  return none

private def mapConst (env : Environment) (n : Name) : Option Name :=
  match table.find? (·.1 == n) with
  | some (_,m) => if env.contains m then some m else none
  | none =>
    match structMap env n with
    | some m => some m
    | none => if env.contains (target n) then some (target n) else none

private def needs (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.any fun n => (mapConst env n).isSome

private def swap (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => (mapConst env n).map fun m => .const m us
    | _ => none

private def inScope (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private partial def visit (n : Name) : StateRefT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if (mapConst (← getEnv) n).isSome then return
  match (← getEnv).find? n with
  | some (.thmInfo d) =>
    for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
      if inScope c then visit c
    let env ← getEnv
    unless needs env d.type || needs env d.value do return
    let name := target n
    let type := swap env d.type
    let value := swap env d.value
    logInfo m!"filter replay of {n}"
    addDecl (.thmDecl { name, type, value, levelParams := d.levelParams })
  | some (.defnInfo d) =>
    for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
      if inScope c then visit c
    let env ← getEnv
    unless needs env d.type || needs env d.value do return
    let name := target n
    let type := swap env d.type
    let value := swap env d.value
    logInfo m!"filter replay of {n}"
    addDecl (.defnDecl { name, type, value, levelParams := d.levelParams, hints := d.hints, safety := d.safety })
  | _ => return

elab "vecf_read " id:ident : command => do
  let n := id.getId
  discard <| liftCoreM ((visit n).run {})
  unless (← getEnv).contains (target n) do
    throwError "No filter form produced for {n}"

end Kernel.Proofs.Direct.SlotModel.VectorIO.FilterReplay

vecf_read Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.callPlanWd
vecf_read Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.startPlanWd
vecf_read Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.invalidPlanWd
vecf_read Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevParkTypedOf
vecf_read Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevKeptFrame
vecf_read Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevRetryReturn

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

variable [Kernel.Proofs.NetworkConfig]

theorem writevDriverFrameF {t : Addr} {c : PlatformState}
    (res : HighCert.TrapResult (fun _ => False) w e a (WritevDoneF w t ret (view a)) c) :
    Frame RunService.DriverWord a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,y,out,rel,_⟩ := res
  exact (out.drv.mono fun _ hp => by
      have r := hp.range
      unfold DwordCompare.Write.FilterDriverWindow
      exact ⟨by omega,by omega⟩).trans
    (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp.input)

theorem writevFilterFrameF {t : Addr} {c : PlatformState}
    (res : HighCert.TrapResult (fun _ => False) w e a (WritevDoneF w t ret (view a)) c) :
    Frame (Window 0x62a9c0 22) a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,y,out,rel,_⟩ := res
  have sub {p : Addr} (hp : Window 0x62a9c0 22 p) : DwordCompare.Write.FilterDriverWindow p := by
    unfold Window at hp
    unfold DwordCompare.Write.FilterDriverWindow
    exact ⟨by omega,by omega⟩
  exact (out.drv.mono fun _ hp => sub hp).trans
    (rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ (driverInF (sub hp)))

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
