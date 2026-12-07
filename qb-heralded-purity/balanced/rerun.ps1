# Run every stage with the same seeds and save its log.
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    foreach ($divisor in 4, 6, 10) {
        foreach ($stage in 'search', 'refine', 'families', 'verify', 'finish') {
            python -B -u "$stage.py" $divisor | Out-File -Encoding utf8 "$stage$divisor.log"
            if ($LASTEXITCODE -ne 0) { throw "$stage.py failed for pi/$divisor" }
        }
    }
    foreach ($stage in 'cover', 'certificate') {
        python -B -u "$stage.py" | Out-File -Encoding utf8 "$stage.log"
        if ($LASTEXITCODE -ne 0) { throw "$stage.py failed" }
    }
}
finally {
    Pop-Location
}
