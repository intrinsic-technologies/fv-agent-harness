import Kernel.Proofs.ProcessSetupScalarWrite
import Kernel.Proofs.FamilyVectorIOWriteFilterAlias

namespace Kernel.Proofs.Direct.ProcessSetup.Vector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.DwordCompare.Write (Source RawPost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

structure Channels (m n : Ram) : Prop where
  same : FsRun.SameChannels m n
  keep : (∀ i, NoRegular m i) → Frame FsRun.Metadata m n

theorem Channels.trans {m n r : Ram} (a : Channels m n) (b : Channels n r) :
    Channels m r :=
  ⟨a.same.trans b.same,fun start => (a.keep start).trans
    (b.keep fun i => NoRegular.channels (start i) a.same)⟩

theorem Channels.tables {m n : Ram} (fr : Frame FsRun.TableBytes m n) :
    Channels m n :=
  ⟨FsRun.TableBytes.channels fr,fun _ => fr.mono fun _ hp => .inl hp⟩

theorem Channels.write {w : InitialWorld} {i : Fin 16} {s ret : Addr} {x z : View}
    (src : Source w i s ret x) (post : RawPost w x i s ret z) :
    FsRun.RuntimeTables w z.ram ∧ Channels x.ram z.ram := by
  obtain ⟨rt,same⟩ := SlotModel.DwordCompare.Write.RawPost.tables src post
  exact ⟨rt,same,fun start => writeMetadata src post (start i)⟩

namespace Rows
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.VectorIO (Kept56 efault)
open Kernel.Proofs.Direct.SlotModel.VectorIO.Writev (HighStack Head)
open scoped X86.Machine.Hardware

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
  chan : Channels x.ram c.ram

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
  chan : Channels x.ram d.ram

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
  chan : Channels x.ram f.ram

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
  chan : Channels x.ram v.ram

structure WAtExitF (w : InitialWorld) (t ret : Addr) (x g : View) : Prop where
  pc : g.pc = 0x202a9f
  sp : g.regs[4] = t+64
  words : UserCopy.Words (t+328) ret x g.ram
  kept : Frame SysTransition.WriteInputs x.ram g.ram
  drv : Frame DwordCompare.Write.FilterDriverWindow x.ram g.ram
  high : Frame (HighStack t) x.ram g.ram
  tables : Direct.FsRun.RuntimeTables w g.ram
  chan : Channels x.ram g.ram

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
  chan : Channels x.ram y.ram

end Rows

namespace Replay
open Lean Elab Command

private def source : Name := `Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
private def rows : Name := `Kernel.Proofs.Direct.ProcessSetup.Vector.Rows
private def rowNames : List Name := [`WRoundF,`WInnerF,`WBackF,`WCopiedF,`WAtExitF,`WritevDoneF]

private def target (n : Name) : Name :=
  if n == source ++ `writevTrapPlanF0 then rows ++ `plan else rows ++ n

private def names : List (Name × Name) :=
  [(``FsRun.SameChannels,``Channels),
   (``FsRun.SameChannels.trans,``Channels.trans),
   (``FsRun.TableBytes.channels,``Channels.tables),
   (``SlotModel.DwordCompare.Write.RawPost.tables,``Channels.write)]

private def replacement (env : Environment) (n : Name) : Option Name := Id.run do
  if let some (_,m) := names.find? (·.1 == n) then return some m
  for row in rowNames do
    if (source ++ row).isPrefixOf n then
      let m := n.replacePrefix source rows
      if env.contains m then return some m
  return if env.contains (target n) then some (target n) else none

private def rewriteRows (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => (replacement env n).map fun m => .const m us
    | _ => none

private def inWritev : Name → Bool
  | .str n s => s == "Writev" || inWritev n
  | .num n _ => inWritev n
  | .anonymous => false

private partial def visit (n : Name) : StateRefT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if (replacement (← getEnv) n).isSome then return
  let some info := (← getEnv).find? n | return
  let some body := (match info with
    | .thmInfo d => some d.value
    | .defnInfo d => some d.value
    | _ => none) | return
  for c in info.type.getUsedConstants ++ body.getUsedConstants do
    if inWritev c then visit c
  let env ← getEnv
  let type := rewriteRows env info.type
  let value := rewriteRows env body
  if type == info.type && value == body then return
  let name := target n
  let levelParams := info.levelParams
  match info with
  | .thmInfo _ => addDecl (.thmDecl { name, type, value, levelParams })
  | .defnInfo d =>
    addDecl (.defnDecl { name, type, value, levelParams, hints := d.hints, safety := d.safety })
  | _ => throwError "Unexpected writev declaration {n}"

run_cmd do
  let root := source ++ `writevTrapPlanF0
  discard <| liftCoreM ((visit root).run {})
  unless (← getEnv).contains (target root) do
    throwError "Missing writev plan with the metadata frame"

end Replay
end Kernel.Proofs.Direct.ProcessSetup.Vector
